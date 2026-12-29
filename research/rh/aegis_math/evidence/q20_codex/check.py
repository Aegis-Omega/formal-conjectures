# Copyright 2026 The Formal Conjectures Authors.
# Licensed under the Apache License, Version 2.0. See LICENSE in the project root.
"""Offline checks on the recorded files. No toolchain invocations or downloads."""
from pathlib import Path
import csv
import hashlib
import json
import lzma

ROOT = Path(__file__).resolve().parent
AX = "[propext, Classical.choice, Quot.sound]"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(stem, count, roots, expected):
    meta = json.loads((ROOT / (stem + ".json")).read_text())
    blob = lzma.decompress((ROOT / (stem + ".log.xz")).read_bytes())
    require(meta["rc"] == 0, stem + " exit status")
    require(meta["input_sha"] == meta["input_after"], stem + " inputs")
    require(digest(blob) == meta["log_sha"] == expected, stem + " uncompressed digest")
    lines = blob.decode().splitlines()
    cover = f"COVERAGE matched={count} missing=0 mismatches=0 generated_extra=1795"
    targets = [f"ACCEPTED theorem=AegisOmega.{name}_riemannHypothesis "
               "type=RiemannHypothesis exact_type=true exact_body=true" for name in roots]
    require(lines[-1-len(targets):] == [cover, *targets], stem + " terminal comparison")
    require(lines.count("TILT_RECHECK exact_type=true exact_body=true") == 1, stem + " tilt")
    print(stem, count, expected)


def sources(patch, table, source_dir, expected, terminal, name):
    with (ROOT / table).open() as fp:
        versions = {r["module"]: r for r in csv.DictReader(fp, delimiter="\t")}
    pieces = (ROOT / patch).read_bytes().split(b"diff --git ")[1:]
    require(len(pieces) == expected, "diff length")
    seen = set()
    for part in pieces:
        lines = part.splitlines(keepends=True)
        require(lines[2] == b"--- /dev/null\n" and lines[4].startswith(b"@@ -0,0 "), patch)
        ident = Path(lines[3].decode().strip()).stem
        require(ident in versions and ident not in seen, ident)
        require(all(line.startswith(b"+") for line in lines[5:]), ident + " diff syntax")
        data = b"".join(line[1:] for line in lines[5:])
        require(digest(data) == versions[ident]["source"], ident + " source")
        log = (ROOT / source_dir / (ident + ".log")).read_bytes()
        if "log" in versions[ident]:
            require(digest(log) == versions[ident]["log"], ident + " log")
        text = log.decode().splitlines()
        require(text[0].split()[0] == digest(data), ident + " log/source")
        require("LEAN_RC=0" in text and "LEANCHECKER_RC=0" in text, ident + " status")
        if ident == terminal:
            require(f"theorem {name} : RiemannHypothesis :=" in text, ident + " type")
            require(f"'{name}' depends on axioms: {AX}" in text, ident + " axiom report")
            print(ident, digest(data), versions[ident].get("olean") or versions[ident]["object"])
        seen.add(ident)
    require(terminal in seen, "missing root")


def main():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        h, path = line.split("  ", 1)
        rel = Path(path)
        require(not rel.is_absolute() and ".." not in rel.parts, path)
        require(digest((ROOT / rel).read_bytes()) == h, path)
    replay("Q17/evidence/full", 218465, ["split"],
           "a2e7315570b6a2a4eaf5fa26232fda67b3934cc93e26990f371b04d06a644bd1")
    replay("direct/evidence/both", 218506, ["split", "weighted_split"],
           "33c5ce4726736a81d16a0f90cc0970a696cb18f37b22039830a50ea74b1c70d9")
    sources("join/new-six.patch", "join/PROFILE.tsv", "join/log",
            6, "AegisFixedRiemannV1", "AegisOmega.fixed_riemannHypothesis")
    sources("sharp/eight.patch", "sharp/check/built.tsv", "sharp/logs",
            8, "AegisSharpRootsV1", "AegisOmega.Sharp.sharp_riemannHypothesis")
    for file, marker in [
        ("Q17/evidence/negative.log", "rejected=declTypeMismatch"),
        ("direct/evidence/identity.log", "Eq.refl @DirectProof.New.Variety.tiltTheory"),
        ("join/evidence/audit.log", "NEW 87 mismatches=0 terminal_exact=true"),
        ("sharp/logs/BindSharp.log", "NEW 73 mismatches=0 terminal_exact=true"),
    ]:
        require(marker in (ROOT / file).read_text(), file)
    print("Recorded evidence consistent. No proof replay performed by this script.")


if __name__ == "__main__":
    main()
