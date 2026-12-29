# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Verify exact-head RH proof evidence and prepare an upstream submission patch."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OFFICIAL_MODULE = "FormalConjectures.Millennium.RiemannHypothesis"
OFFICIAL_SOURCE = "FormalConjectures/Millennium/RiemannHypothesis.lean"
DEEP_MIND_REPOSITORY = "google-deepmind/formal-conjectures"
DEEP_MIND_BASELINE_COMMIT = "a7b87c8d0bb60e73782045d614d4a24907b87b8a"
DEEP_MIND_TARGET_BLOB = "5b1dcd5c46ab4a5f449d7d4a5c5ddce7c89c3542"
DEEP_MIND_PROOFS_POLICY_BLOB = "edf4eb1afdbf0182fd9ac603d0f23adf97003d4c"
FORK_TARGET_BLOB = "b276e96f7a532565ba4bf6dff73f10538766f132"
CHECKPOINTS = {
    "pr91_headers_ancestor": "d6dc5256a0a73773438cad49da222ff239b3aaf6",
    "pr89_proof_ancestor": "5d7425dcc6f4137b2cf3f57bc953504135a388e6",
    "pr88_assembly_ancestor": "aacdd511877e3e725dbee05b1167ee38b681ab31",
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_official_inputs(root: Path, head: str) -> bytes:
    """Match both the recorded commit and unfiltered bytes to the fork pin and policy pin."""
    for path, expected, label in (
        (OFFICIAL_SOURCE, FORK_TARGET_BLOB, "OFFICIAL_RH_TARGET_SOURCE"),
        ("PROOFS.md", DEEP_MIND_PROOFS_POLICY_BLOB, "UPSTREAM_PROOFS_POLICY"),
    ):
        source = root / path
        if not source.is_file() or source.is_symlink():
            raise RuntimeError(f"{label}_MISSING")
        committed = subprocess.run(
            ["git", "rev-parse", "--verify", f"{head}:{path}"],
            cwd=root, text=True, capture_output=True)
        working = subprocess.check_output(
            ["git", "hash-object", "--no-filters", "--", path], cwd=root, text=True).strip()
        if committed.returncode or committed.stdout.strip() != expected or working != expected:
            raise RuntimeError(f"{label}_DRIFT")
    return upstream_bytes(root, (root / OFFICIAL_SOURCE).read_bytes())


def upstream_bytes(root: Path, local: bytes) -> bytes:
    """Undo only the reviewed fork edits. Require the exact upstream blob including whitespace."""
    source = local
    for edit, original in (
        (b'import FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1\n',
         b''),
        (b'  exact AegisOmega.fixed_riemannHypothesis\n',
         b'  sorry\n'),
        (b'@[category research solved, AMS 11]\ntheorem riemannHypothesis',
         b'@[category research open, AMS 11]\ntheorem riemannHypothesis'),
    ):
        if source.count(edit) != 1:
            raise RuntimeError("UPSTREAM_PROJECTION_DRIFT")
        source = source.replace(edit, original)
    original_blob = subprocess.check_output(
        ["git", "hash-object", "--stdin"], input=source, cwd=root).decode().strip()
    if original_blob != DEEP_MIND_TARGET_BLOB:
        raise RuntimeError("UPSTREAM_PROJECTION_DRIFT")
    return source


def check_upstream_patch(source: bytes, patch: str) -> None:
    """The patch targets the pinned statement repository, never the fork's proof body."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        name = root / OFFICIAL_SOURCE
        name.parent.mkdir(parents=True, exist_ok=True)
        name.write_bytes(source)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "add", "--", OFFICIAL_SOURCE], cwd=root, check=True)
        subprocess.run(["git", "apply", "--check", "--index", "-"], cwd=root, text=True,
                       input=patch, capture_output=True, check=True)


def closed_candidates(rows: list[dict]) -> list[dict]:
    """Only Lean-reported definitional equality and permissible kernel axioms count."""
    return sorted((
        row for row in rows
        if row.get("type_defeq_riemann_hypothesis") is True
        and row.get("has_body") is True
        and row.get("is_axiom") is False
        and isinstance(row.get("axioms"), list)
        and set(row["axioms"]) <= ALLOWED_AXIOMS
        and isinstance(row.get("identifier"), str)
    ), key=lambda row: row["identifier"])


def make_probe(module: str, identifier: str) -> str:
    if not all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.']*", name)
               for name in (module, identifier)):
        raise ValueError("Invalid Lean module or declaration name")
    return (f"import {module}\n\n"
            f"example : _root_.RiemannHypothesis := {identifier}\n"
            f"#print axioms {identifier}\n")


def audited_axioms(text: str, identifier: str) -> set[str] | None:
    """Match the requested declaration only, never an unrelated audit."""
    target = re.escape(identifier)
    m = re.search(r"'" + target + r"' depends on axioms:\s*\[([^]]*)\]", text)
    if m:
        return {a.strip() for a in m.group(1).split(",") if a.strip()}
    if re.search(r"'" + target + r"' does not depend on any axioms", text):
        return set()
    return None


def tracked_source(root: Path, record: dict, identifier: str) -> tuple[str, int] | None:
    path = record.get("source")
    if not isinstance(path, str) or not path.endswith(".lean"):
        return None
    rel = Path(path)
    if rel.is_absolute() or ".." in rel.parts or not (root / rel).is_file():
        return None
    # A manifest hash alone is not evidence that the working source came
    # from the recorded HEAD. Bind the actual bytes to the committed blob.
    committed_blob = subprocess.run(
        ["git", "rev-parse", "--verify", f"HEAD:{rel.as_posix()}"],
        cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    working_blob = subprocess.run(
        ["git", "hash-object", "--", rel.as_posix()],
        cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if (committed_blob.returncode != 0 or working_blob.returncode != 0
            or committed_blob.stdout.strip() != working_blob.stdout.strip()
            or sha256(root / rel) != record.get("sha256")):
        return None
    name = identifier.rsplit(".", 1)[-1]
    pattern = re.compile(r"^\s*(?:(?:noncomputable|private|protected)\s+)*"
                         r"(?:theorem|lemma|def|opaque)\s+" + re.escape(name) + r"\b")
    for number, line in enumerate((root / rel).read_text().splitlines(), 1):
        if pattern.search(line):
            return rel.as_posix(), number
    return None


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    out = root / "evidence-cofinal" / "assembly"
    out.mkdir(parents=True, exist_ok=True)
    graph_path = out / "environment-rh-candidates.json"
    manifest_path = root / "evidence-cofinal" / "source-manifest.json"
    if not graph_path.is_file() or not manifest_path.is_file():
        raise RuntimeError("EXACT_HEAD_KERNEL_EXPORT_NOT_PRESENT")

    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    active_repo = os.environ.get("GITHUB_REPOSITORY")
    if not active_repo or active_repo.count("/") != 1:
        raise RuntimeError("GITHUB_REPOSITORY_NOT_PROVIDED")
    manifest = json.loads(manifest_path.read_text())
    census = json.loads(graph_path.read_text())
    if census.get("defeq_target_type") != "RiemannHypothesis":
        raise RuntimeError("WRONG_RH_TARGET_TYPE")
    if census.get("semantic_declarations_checked", 0) <= 0:
        raise RuntimeError("NO_IMPORTED_ENVIRONMENT_SCAN")
    passport = json.loads((out / "RH_EVIDENCE_PASSPORT.json").read_text())
    if passport.get("exact_replay_sha") != head:
        raise RuntimeError("REPLAY_HEAD_DRIFT")
    upstream = verify_official_inputs(root, head)
    by_module = {row["module"]: row for row in manifest}
    # The canonical theorem is itself an admissible proof if the Lean kernel
    # verifies its body and axioms. Do not reject it merely by declaration name.
    # Source identity still requires this tracked exact-head file.
    if (root / OFFICIAL_SOURCE).is_file():
        by_module[OFFICIAL_MODULE] = {
            "module": OFFICIAL_MODULE,
            "source": OFFICIAL_SOURCE,
            "sha256": sha256(root / OFFICIAL_SOURCE),
        }
    candidates = closed_candidates(census.get("declarations", []))
    status = "NO_CLOSED_RH_DECLARATION_IN_THIS_IMPORTED_ENVIRONMENT"
    declaration = None
    receipt = {
        "schema": "aegis.rh.official-submission-checkpoint.v1",
        "repository": active_repo,
        "exact_head": head,
        "target": "_root_.RiemannHypothesis",
        "upstream_repository": DEEP_MIND_REPOSITORY,
        "upstream_baseline_commit": DEEP_MIND_BASELINE_COMMIT,
        "upstream_target_source_blob": DEEP_MIND_TARGET_BLOB,
        "upstream_proofs_policy_blob": DEEP_MIND_PROOFS_POLICY_BLOB,
        "upstream_target_source_verified": True,
        "upstream_target_verification": "exact_git_blob_after_reversing_reviewed_fork_edits",
        "fork_target_source_blob": FORK_TARGET_BLOB,
        "fork_target_sha256": sha256(root / OFFICIAL_SOURCE),
        "formal_proof_kind": "lean4",
        "upstream_category_if_ready": "research solved",
        "scan_scope": census.get("inspected_count"),
        "referenced_checkpoint_commits": CHECKPOINTS,
        "proof_graph_sha256": sha256(out / "proof-terms.json"),
        "imported_environment_sha256": sha256(graph_path),
        "source_manifest_sha256": sha256(manifest_path),
        "closed_type_candidates": [row["identifier"] for row in candidates],
        "ready_for_official_submission": False,
        "status": status,
    }

    for row in candidates:
        identifier = row["identifier"]
        module = row.get("module")
        if not isinstance(module, str) or module not in by_module:
            continue
        resolved = tracked_source(root, by_module[module], identifier)
        if resolved is None:
            continue
        source_path, line = resolved
        probe = out / "RHOfficialExactTypeProbe.lean"
        probe.write_text(make_probe(module, identifier))
        result = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / "RHOfficialExactTypeProbe.log").write_text(result.stdout)
        actual_axioms = audited_axioms(result.stdout, identifier)
        if result.returncode != 0 or actual_axioms is None or not actual_axioms <= ALLOWED_AXIOMS:
            raise RuntimeError("OFFICIAL_RH_PROOF_TERM_OR_AXIOM_AUDIT_FAILED")
        if actual_axioms != set(row["axioms"]):
            raise RuntimeError("INDEPENDENT_AXIOM_AUDIT_MISMATCH")
        declaration = identifier
        receipt.update({
            "status": "INDEPENDENT_CANONICAL_RH_TERM_KERNEL_AND_AXIOM_PASS",
            "ready_for_official_submission": True,
            "declaration": identifier,
            "module": module,
            "source_path": source_path,
            "source_line": line,
            "axioms": sorted(actual_axioms),
            "probe_log_sha256": sha256(out / "RHOfficialExactTypeProbe.log"),
        })
        template = (root / "research/rh/assembly/upstream-formal-proof.patch.in").read_text()
        # the link names the repository of the verified commit (GITHUB_REPOSITORY), not a fixed one
        patch = template.replace("FINAL_REPOSITORY", active_repo).replace("FINAL_VERIFIED_SHA", head).replace(
            "FINAL_PROOF_PATH", source_path).replace("FINAL_DECLARATION_LINE", str(line))
        if ("FINAL_" in patch
                or "category research solved" not in patch
                or "formal_proof using lean4 at" not in patch):
            raise RuntimeError("UPSTREAM_FORMAL_PROOF_PATCH_CONTRACT_FAILED")
        check_upstream_patch(upstream, patch)
        (out / "upstream-formal-proof.patch").write_text(patch)
        break

    (out / "RH_OFFICIAL_SUBMISSION.json").write_text(
        json.dumps(receipt, sort_keys=True, indent=2) + "\n")
    (out / "RH_OFFICIAL_SUBMISSION.md").write_text(
        "# RH official submission readiness (exact-head)\n\n"
        + f"- Commit: {head}\n- Status: {receipt['status']}\n"
        + f"- Ready: {receipt['ready_for_official_submission']}\n"
        + f"- Canonical type candidates in the imported environment: {len(candidates)}\n"
        + (f"- Verified declaration: {declaration}\n" if declaration else "")
        + "\nScope: imported Lean environment at the exact recorded head.\n")
    print("RH_OFFICIAL_SUBMISSION_STATUS=" + receipt["status"])
    print("RH_OFFICIAL_SUBMISSION_READY=" + str(receipt["ready_for_official_submission"]).lower())
    return 0


if __name__ == "__main__":
    sys.exit(main())
