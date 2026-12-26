#!/usr/bin/env python3
# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed acceptance classifier for the official RH theorem."""

from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys

OFFICIAL = "FormalConjectures/Millennium/RiemannHypothesis.lean"
GOAL = "AEGIS.RHMillenniumGateV10.UniversalZeroQuadraticNonnegativeV10"
WINDOW_GOAL_PATTERN = re.compile(
    r"^∀\s+(?:\(L\s*:\s*ℝ\)|L\s*:\s*ℝ),\s*"
    r"(?:693\s*/\s*2000|\(693\s*/\s*2000\s*:\s*ℝ\))\s*<\s*L\s*→\s*"
    r"(?:AEGIS\.WeilWindowExhaustionV1\.)?WindowArithmeticNonpositiveV1\s+L$"
)
THEOREM = "RiemannHypothesis.riemannHypothesis"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
LEAN_ERROR = re.compile(r"(?m)^(?:[^\n]*?:\d+:\d+:\s*)?error(?:\([^)]*\))?:\s*([^\n]+)$")
LEAN_GOAL = re.compile(r"(?m)^⊢\s*(\S[^\n]*)$")
AXIOMS = re.compile(r"'RiemannHypothesis\.riemannHypothesis' depends on axioms:\s*\[([^]]*)\]", re.S)
AXIOM_FREE = re.compile(r"'RiemannHypothesis\.riemannHypothesis' does not depend on any axioms")

# A declaration in the RH namespace can shadow Mathlib's RiemannHypothesis.
# Generate the same independent Lean probe for both official-target workflows.
OFFICIAL_AUDIT = r"""import Lean
import Mathlib.NumberTheory.LSeries.RiemannZeta
import FormalConjectures.Millennium.RiemannHypothesis

#check (_root_.RiemannHypothesis.riemannHypothesis : _root_.RiemannHypothesis)
example : _root_.RiemannHypothesis := _root_.RiemannHypothesis.riemannHypothesis

open Lean in
run_cmd do
  let env ← getEnv
  let expected := `RiemannHypothesis
  let target := `RiemannHypothesis.riemannHypothesis
  let some (.thmInfo thm) := env.find? target
    | throwError "missing official theorem"
  unless thm.type.isConstOf expected do
    throwError "official theorem has the wrong type"
  for (decl, owner) in [(expected, `Mathlib.NumberTheory.LSeries.RiemannZeta),
                        (target, `FormalConjectures.Millennium.RiemannHypothesis)] do
    let some idx := env.getModuleIdxFor? decl
      | throwError "missing module for {decl}"
    unless env.header.moduleNames[idx.toNat]! == owner do
      throwError "unexpected module for {decl}"
  IO.println "RH_EXACT_TYPE_AND_OWNER=PASS"
#print axioms RiemannHypothesis.riemannHypothesis
"""
TYPE_CHECK = "RH_EXACT_TYPE_AND_OWNER=PASS"
KERNEL_CHECK = "RH_KERNEL_REPLAY=PASS"


def rh_body(source: str) -> str | None:
    dec = re.search(r"(?m)^theorem\s+riemannHypothesis\s*:\s*(?:_root_\.)?RiemannHypothesis\s*:=\s*by\s*$", source)
    if dec is None:
        return None
    rest = source[dec.end():]
    end = re.search(r"(?m)^end\s+RiemannHypothesis\s*$", rest)
    return rest[:end.start()] if end else None

def direct_source_disposition(source: str, *, require_bridge: bool = True) -> str:
    body = rh_body(source)
    if body is None:
        return "OFFICIAL_RH_DECLARATION_MISSING"
    if re.search(r"\b(?:sorry|sorryAx|admit|axiom)\b", body):
        return "OFFICIAL_RH_PLACEHOLDER"
    # These two AEGIS roots are legacy files. Lean 4.33 rejects either import
    # from a file using the new module system, even with "public import".
    imports = re.findall(r"(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+(?:all[ \t]+)?(\S+)", source)
    if re.search(r"(?m)^module[ \t]*(?:--.*)?$", source) and any(
        name in {"RHRestrictedWeilCriterionV13", "RHSmallWindowCanonicalJoinV1"} for name in imports
    ):
        return "OFFICIAL_RH_LEGACY_IMPORT_IN_MODULE"
    if require_bridge and "RHRestrictedWeilCriterionV13" not in imports:
        return "DIRECT_BRIDGE_IMPORT_MISSING"
    return "DIRECT_SOURCE_READY_FOR_COMPILATION"

def classify(source: str, log: str, lean_exit: int, axioms_log: str | None = None) -> tuple[str, list[str]]:
    body = rh_body(source)
    if body is None or re.search(r"\b(?:sorry|sorryAx|admit|axiom)\b", body):
        return "TARGET_SOURCE_INVALID", []
    errors = LEAN_ERROR.findall(log)
    goals = LEAN_GOAL.findall(log)
    if lean_exit != 0:
        if errors == ["unsolved goals"] and goals == [GOAL]:
            return "OPEN_UNIVERSAL_ZERO_QUADRATIC", errors
        if (errors == ["unsolved goals"] and len(goals) == 1
                and WINDOW_GOAL_PATTERN.fullmatch(goals[0])
                and "import RHSmallWindowCanonicalJoinV1" in source
                and "apply AEGIS.RHSmallWindowCanonicalJoinV1.riemannHypothesis_of_above_693_over_2000_v1" in body):
            return "OPEN_PROVED_WINDOW_COMPLEMENT", errors
        return "COMPILER_FAILURE_UNEXPECTED", errors
    if errors or goals or "sorryAx" in log:
        return "COMPILER_OUTPUT_INVALID", errors
    if axioms_log is None:
        return "COMPILED_AWAITING_AXIOM_AUDIT", []
    if re.search(r"(?m)^.*\berror(?:\([^)]*\))?:", axioms_log) or "sorryAx" in axioms_log:
        return "AXIOM_AUDIT_FAILED", []
    reports = AXIOMS.findall(axioms_log)
    count = len(reports) + len(AXIOM_FREE.findall(axioms_log))
    if count == 0:
        return "AXIOM_AUDIT_MISSING", []
    if count != 1:
        return "AXIOM_AUDIT_FAILED", []
    if reports:
        axioms = {name.strip() for name in reports[0].split(",")}
        if not axioms.issubset(ALLOWED_AXIOMS):
            return "AXIOM_AUDIT_FAILED", []
    if TYPE_CHECK not in axioms_log.splitlines():
        return "OFFICIAL_RH_TYPE_UNVERIFIED", []
    if KERNEL_CHECK not in axioms_log.splitlines():
        return "OFFICIAL_RH_KERNEL_UNVERIFIED", []
    return "FORMAL_RH_CLOSED", []

# External probe: the official file stays the reviewed upstream bytes, and a
# separate Lean file checks a named term against Mathlib's RiemannHypothesis.
UPSTREAM_TARGET_BLOB = "d61564428c03040e5d0161bc03721333dabdea19"
EXTERNAL_TYPE_CHECK = "RH_EXTERNAL_TERM_TYPE_AND_OWNER=PASS"
LEAN_NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9.']*")


def git_blob(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def external_probe(module: str, term: str) -> str:
    if not (LEAN_NAME.fullmatch(module) and LEAN_NAME.fullmatch(term)):
        raise ValueError("invalid Lean module or term name")
    return f"""import Lean
import Mathlib.NumberTheory.LSeries.RiemannZeta
import {module}

example : _root_.RiemannHypothesis := {term}

open Lean in
run_cmd do
  let env ← getEnv
  let some (.thmInfo thm) := env.find? `{term}
    | throwError "missing external theorem"
  unless thm.type.isConstOf `RiemannHypothesis do
    throwError "external theorem has the wrong type"
  for (decl, owner) in [(`RiemannHypothesis, `Mathlib.NumberTheory.LSeries.RiemannZeta),
                        (`{term}, `{module})] do
    let some idx := env.getModuleIdxFor? decl
      | throwError "missing module for {{decl}}"
    unless env.header.moduleNames[idx.toNat]! == owner do
      throwError "unexpected module for {{decl}}"
  IO.println "{EXTERNAL_TYPE_CHECK}"
#print axioms {term}
"""


def classify_external(source: bytes, term: str, log: str, lean_exit: int,
                      kernel_log: str | None) -> str:
    if git_blob(source) != UPSTREAM_TARGET_BLOB:
        return "OFFICIAL_RH_TARGET_SOURCE_DRIFT"
    if lean_exit != 0 or LEAN_ERROR.findall(log) or "sorryAx" in log:
        return "EXTERNAL_TERM_COMPILE_FAILED"
    if EXTERNAL_TYPE_CHECK not in log.splitlines():
        return "EXTERNAL_TERM_TYPE_UNVERIFIED"
    name = re.escape(term)
    reports = re.findall(r"'" + name + r"' depends on axioms:\s*\[([^]]*)\]", log, re.S)
    free = re.findall(r"'" + name + r"' does not depend on any axioms", log)
    if len(reports) + len(free) != 1:
        return "AXIOM_AUDIT_MISSING" if not (reports or free) else "AXIOM_AUDIT_FAILED"
    if reports and not {a.strip() for a in reports[0].split(",")} <= ALLOWED_AXIOMS:
        return "AXIOM_AUDIT_FAILED"
    if (kernel_log is None or KERNEL_CHECK not in kernel_log.splitlines()
            or re.search(r"(?m)\berror(?:\([^)]*\))?:", kernel_log)):
        return "EXTERNAL_TERM_KERNEL_UNVERIFIED"
    return "EXTERNAL_RH_TERM_KERNEL_AND_AXIOM_PASS"


def external_main(args: argparse.Namespace, original: bytes) -> int:
    data = {
        "schema": "aegis.rh.external-term-gate.v1",
        "file": OFFICIAL, "term": args.external_term, "module": args.external_module,
        "head_sha": os.environ.get("RH_EXACT_HEAD", "UNVERIFIED"),
        "source_git_blob": git_blob(original),
        "upstream_target_blob": UPSTREAM_TARGET_BLOB,
        # A kernel pass is evidence for review, not a promotion by itself.
        "rh_proven_unconditionally": None,
    }
    if args.write_external_probe:
        status = ("EXTERNAL_PROBE_WRITTEN" if data["source_git_blob"] == UPSTREAM_TARGET_BLOB
                  else "OFFICIAL_RH_TARGET_SOURCE_DRIFT")
        if status == "EXTERNAL_PROBE_WRITTEN":
            args.write_external_probe.write_text(
                external_probe(args.external_module, args.external_term), encoding="utf-8")
        ok = status == "EXTERNAL_PROBE_WRITTEN"
    else:
        log = args.log.read_text(encoding="utf-8")
        kernel = args.axioms_log.read_text(encoding="utf-8") if args.axioms_log else None
        status = classify_external(original, args.external_term, log, args.lean_exit, kernel)
        ok = status == "EXTERNAL_RH_TERM_KERNEL_AND_AXIOM_PASS"
    data["disposition"] = status
    # True only after the full external pass: the Lean kernel accepted the term for
    # Mathlib's RiemannHypothesis with standard axioms. Community acceptance of the
    # mathematics is a separate question, so rh_proven_unconditionally stays None.
    data["formal_lean_proof"] = status == "EXTERNAL_RH_TERM_KERNEL_AND_AXIOM_PASS"
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"RH_EXTERNAL_TERM_DISPOSITION={status}")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--source", type=Path, required=True)
    preflight = p.add_mutually_exclusive_group()
    preflight.add_argument("--direct-source-preflight", action="store_true")
    preflight.add_argument("--source-preflight", action="store_true")
    p.add_argument("--log", type=Path)
    p.add_argument("--lean-exit", type=int)
    p.add_argument("--receipt", type=Path, required=True)
    p.add_argument("--axioms-log", type=Path)
    p.add_argument("--write-audit", type=Path, help="write the Lean audit after a successful compile")
    p.add_argument("--external-term", help="term checked against _root_.RiemannHypothesis")
    p.add_argument("--external-module", help="module that declares --external-term")
    p.add_argument("--write-external-probe", type=Path)
    args = p.parse_args(argv)
    if not args.source.as_posix().endswith(OFFICIAL):
        p.error("--source must be the actual official RH file")
    original = args.source.read_bytes()
    if args.external_term or args.external_module or args.write_external_probe:
        if not (args.external_term and args.external_module):
            p.error("--external-term and --external-module go together")
        if args.direct_source_preflight or args.source_preflight or args.write_audit:
            p.error("external probe mode does not mix with official-target modes")
        if not args.write_external_probe and (args.log is None or args.lean_exit is None):
            p.error("--log and --lean-exit are required for external classification")
        return external_main(args, original)
    if args.direct_source_preflight or args.source_preflight:
        if any(x is not None for x in (args.log, args.lean_exit, args.axioms_log, args.write_audit)):
            p.error("source preflight does not accept compile or axiom results")
        status = direct_source_disposition(original.decode("utf-8"), require_bridge=args.direct_source_preflight)
        data = {
            "schema": "aegis.rh.direct-source-preflight.v1",
            "target": THEOREM, "file": OFFICIAL,
            "source_sha256": hashlib.sha256(original).hexdigest(),
            "head_sha": os.environ.get("RH_EXACT_HEAD", "UNVERIFIED"),
            "disposition": status, "rh_proven_unconditionally": None,
        }
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"RH_EXACT_HEAD={data['head_sha']} RH_SOURCE_SHA256={data['source_sha256']}")
        print(f"RH_DIRECT_SOURCE_DISPOSITION={status}")
        if status != "DIRECT_SOURCE_READY_FOR_COMPILATION" and os.environ.get("GITHUB_ACTIONS") == "true":
            print(f"::notice file={OFFICIAL}::{THEOREM} source disposition {status}. "
                  "Preflight only records it; compilation continues and the final gate stays fail-closed.")
        # Non-admitting preflight: it records the source and never stops the
        # replay. Admission is decided only by the final compile and axiom gate.
        return 0
    if args.log is None or args.lean_exit is None:
        p.error("--log and --lean-exit are required for compilation classification")
    log = args.log.read_text(encoding="utf-8")
    ax = args.axioms_log.read_text(encoding="utf-8") if args.axioms_log else None
    status, errors = classify(original.decode("utf-8"), log, args.lean_exit, ax)
    if args.write_audit and status == "COMPILED_AWAITING_AXIOM_AUDIT":
        args.write_audit.write_text(OFFICIAL_AUDIT, encoding="utf-8")
    receipt = {
        "schema": "aegis.rh.official-target-gate.v1",
        "target": THEOREM,
        "file": OFFICIAL,
        "head_sha": os.environ.get("RH_EXACT_HEAD", "UNVERIFIED"),
        "source_sha256": hashlib.sha256(original).hexdigest(),
        "lean_exit_code": args.lean_exit,
        "compiler_errors": errors,
        "expected_residual": (
            GOAL if status == "OPEN_UNIVERSAL_ZERO_QUADRATIC" else
            "WINDOW_SIGN_FOR_ALL_L_GT_693_OVER_2000"
            if status == "OPEN_PROVED_WINDOW_COMPLEMENT" else None
        ),
        "disposition": status,
        "rh_proven_unconditionally": status == "FORMAL_RH_CLOSED",
    }
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"RH_TARGET_DISPOSITION={status}")
    print(f"RH_TARGET_RECEIPT={args.receipt}")
    return 0 if status in {"COMPILED_AWAITING_AXIOM_AUDIT", "FORMAL_RH_CLOSED"} else 1

if __name__ == "__main__":
    sys.exit(main())
