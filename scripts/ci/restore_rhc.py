#!/usr/bin/env python3
# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Read-only transport for the source-bound RHC workflows.

The downloaded names are never used as destinations. The workflows still
verify ALL sources, context stamps and the original 314/317 binary set.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

REPO = "Aegis-Omega/formal-conjectures"
LOCK = json.loads(Path(__file__).with_name("rhc-49552986648.json").read_text())
BACKUP = f"AEGIS-rhc-{LOCK['run']}-14-originals.zip"
FINAL = {"RHConsolidatedV1", "RHWindowL105FinalV1", "RHKreinL105AllV1"}


def checked(raw, digest):
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError("RHC_ARCHIVE_DIGEST_DRIFT")
    return raw


def replay_archive():
    """Rebuild the byte-exact 14 ZIPs of the successful replay from an older release."""
    pin = LOCK["replay"]
    tag = pin["dictionary_tag"]
    source = subprocess.check_output([
        "gh", "release", "download", tag, "--repo", REPO,
        "--pattern", pin["dictionary_asset"], "--output", "-",
    ])
    patch = Path(__file__).with_name(pin["delta_file"]).read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        dictionary = Path(tmp) / "reference.zip"
        dictionary.write_bytes(checked(source, pin["dictionary_sha256"]))
        raw = subprocess.check_output(
            ["zstd", "-q", "-d", "-c", f"--patch-from={dictionary}"],
            input=checked(patch, pin["delta_sha256"]),
        )
    return checked(raw, pin["backup"])


def inputs(names, archive):
    pin = LOCK
    if archive is None:
        path = f"repos/{REPO}/actions/runs/{LOCK['run']}/artifacts?per_page=100"
        data = json.loads(subprocess.check_output(["gh", "api", path]))
        available = {a["id"]: a["name"] for a in data["artifacts"] if not a["expired"]}
        if all(available.get(LOCK["archives"][n][0]) == n for n in names):
            print("RHC_SOURCE=actions", LOCK["run"])
            for name in names:
                aid, digest = LOCK["archives"][name]
                raw = subprocess.check_output(
                    ["gh", "api", f"repos/{REPO}/actions/artifacts/{aid}/zip"])
                yield name, checked(raw, digest)
            return
        # Preserve the original mirror. Never turn a digest error into a retry.
        tag = f"rhc-{LOCK['run']}"
        found = subprocess.run(["gh", "release", "view", tag, "--repo", REPO,
                                "--json", "tagName"], capture_output=True)
        if found.returncode == 0:
            print("RHC_SOURCE=release", BACKUP)
            raw = subprocess.check_output(["gh", "release", "download", tag, "--repo", REPO,
                                           "--pattern", BACKUP, "--output", "-"])
        elif found.stderr.strip() == b"release not found":
            pin = LOCK["replay"]
            print("RHC_SOURCE=delta", pin["run"], pin["head"], pin["dictionary_tag"])
            raw = replay_archive()
        else:
            found.check_returncode()
    else:
        print("RHC_SOURCE=local", archive)
        raw = archive.read_bytes()
        if hashlib.sha256(raw).hexdigest() == LOCK["replay"]["backup"]:
            pin = LOCK["replay"]
    with ZipFile(io.BytesIO(checked(raw, pin["backup"]))) as bundle:
        for name in names:
            yield name, checked(bundle.read(name + ".zip"), pin["archives"][name][1])


def verify_context(count):
    provider = "LI_CRITERION_SHA" if count == 181 else "LI_PROVIDER_SHA"
    ctx = hashlib.sha256(b"AEGIS_RHC_CHECKPOINT_ABI_V2_NO_SORRY\\0" + b"".join(
        Path(p).read_bytes() for p in ("lean-toolchain", "lake-manifest.json",
            "lakefile.toml", "research/rh/consolidated_v1/li-provider.patch"))
        + os.environ[provider].encode()).hexdigest()
    if ctx != os.environ["SOURCE_CONTEXT_SHA256"]:
        raise ValueError("RHC_BUILD_CONTEXT_DRIFT")
    return ctx


def verify_base(directory, manifest, mods, ctx):
    """Bind the slack inputs before making any object visible to Lean."""
    for row in manifest:
        if row["module"] not in mods:
            continue
        checked(Path(row["path"]).read_bytes(), row["sha256"])
        obj = directory / (row["module"].replace(".", "/") + ".olean")
        checked(obj.read_bytes(), Path(str(obj) + ".sha256").read_text().strip())
        if (Path(str(obj) + ".source.sha256").read_text().strip() != row["sha256"]
                or Path(str(obj) + ".context.sha256").read_text().strip() != ctx):
            raise ValueError("RHC_STAMP_DRIFT:" + row["module"])


def restore(count, dest, archive=None):
    if (str(LOCK["run"]), LOCK["head"]) != (os.environ["SOURCE_RUN"], os.environ["SOURCE_HEAD"]):
        raise ValueError("RHC_LOCK_ORIGIN_DRIFT")
    if dest.exists():
        raise FileExistsError(dest)
    body = checked(Path("research/rh/consolidated_v1/manifest.json").read_bytes(),
                   os.environ["SOURCE_MANIFEST_SHA256"])
    mods = {r["module"] for r in json.loads(body)}
    if len(mods) != 317 or not FINAL <= mods or count not in (181, 314, 317):
        raise ValueError("RHC_BAD_MANIFEST_OR_COUNT")
    ctx = verify_context(count)
    names = set(LOCK["archives"])
    if count in (181, 314):
        mods -= FINAL
        names.remove("rhc-final")
    if count == 181:
        names = {"rhc-base"}
        mods = {m for m in mods if not m.startswith("RHKreinL105Batch") or m == "RHKreinL105BatchV1"}
        if len(mods) != count:
            raise ValueError("RHC_BASE_PARTITION_DRIFT")
    expected = {m.replace(".", "/") + ".olean" + suffix for m in mods
                for suffix in ("", ".sha256", ".source.sha256", ".context.sha256")}
    if count == 317:
        expected.add("rhc-checkpoint-final.json")
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        for name, raw in inputs(sorted(names), archive):
            with ZipFile(io.BytesIO(raw)) as z:
                for member in z.infolist():
                    key = member.filename
                    if key.startswith("rhc-checkpoint-") and key != "rhc-checkpoint-final.json":
                        continue
                    if key not in expected:
                        raise ValueError("RHC_UNEXPECTED_OR_DUPLICATE_FILE:" + key)
                    expected.remove(key)
                    path = Path(tmp) / key
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(z.read(member))
        if expected:
            raise ValueError("RHC_INCOMPLETE:" + min(expected))
        if count == 181:
            verify_base(Path(tmp), json.loads(body), mods, ctx)
        Path(tmp).rename(dest)
    print("RHC_RESTORED", count)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("count", type=int, choices=[181, 314, 317])
    p.add_argument("dest", type=Path)
    p.add_argument("--archive", type=Path)
    args = p.parse_args()
    restore(args.count, args.dest, args.archive)
