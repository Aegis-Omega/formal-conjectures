# Copyright 2026 The Formal Conjectures Authors.
# SPDX-License-Identifier: Apache-2.0
"""Fail-closed tests for the exact target."""
import sys
import unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from rh_official_target_gate import (
    EXTERNAL_TYPE_CHECK, GOAL, KERNEL_CHECK, OFFICIAL, OFFICIAL_AUDIT, TYPE_CHECK, classify,
    classify_external, direct_source_disposition, external_probe, main,
)

SOURCE = """import FormalConjecturesUtil
namespace RiemannHypothesis
theorem riemannHypothesis : RiemannHypothesis := by
  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13
end RiemannHypothesis
namespace GRH
theorem generalized_riemann_hypothesis : False := by
  sorry
end GRH
"""
EXPECTED = f"""FormalConjectures/Millennium/RiemannHypothesis.lean:59:49: error: unsolved goals
⊢ {GOAL}
FormalConjectures/Millennium/RiemannHypothesis.lean:81:8: warning: declaration uses sorry
"""

STANDARD_REPORT = "'RiemannHypothesis.riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]"
NO_AXIOMS = "'RiemannHypothesis.riemannHypothesis' does not depend on any axioms"


class TargetGateTests(unittest.TestCase):
    def test_exact_residual_is_open_not_success(self):
        self.assertEqual(classify(SOURCE, EXPECTED, 1)[0], "OPEN_UNIVERSAL_ZERO_QUADRATIC")
    def test_proved_693_window_remainder_stays_open(self):
        log = (
            "FormalConjectures/Millennium/RiemannHypothesis.lean:60:49: error: unsolved goals\n"
            "⊢ ∀ (L : ℝ), 693 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
        )
        source = SOURCE.replace(
            "import FormalConjecturesUtil",
            "import FormalConjecturesUtil\nimport RHSmallWindowCanonicalJoinV1").replace(
            "apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
            "apply AEGIS.RHSmallWindowCanonicalJoinV1.riemannHypothesis_of_above_693_over_2000_v1")
        self.assertEqual(classify(source, log, 1)[0], "OPEN_PROVED_WINDOW_COMPLEMENT")
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_unverified_large_window_source_is_not_rh(self):
        log = (
            "error: unsolved goals\n"
            "⊢ ∀ L : ℝ, 694 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
        )
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_extra_goal_with_693_window_fails_closed(self):
        log = (
            "error: unsolved goals\n"
            "⊢ ∀ L : ℝ, 693 / 2000 < L → "
            "AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L\n"
            "⊢ False\n"
        )
        self.assertEqual(classify(SOURCE, log, 1)[0], "COMPILER_FAILURE_UNEXPECTED")

    def test_correct_residual_with_additional_error_fails(self):
        self.assertEqual(classify(SOURCE, EXPECTED + "error: unknown identifier x\n", 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_different_residual_fails(self):
        self.assertEqual(classify(SOURCE, EXPECTED.replace(GOAL, "True"), 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_two_goals_fail(self):
        self.assertEqual(classify(SOURCE, EXPECTED + f"⊢ {GOAL}\n", 1)[0], "COMPILER_FAILURE_UNEXPECTED")
    def test_success_without_ax_check_not_promoted(self):
        self.assertEqual(classify(SOURCE, "GRH warning: sorry", 0)[0], "COMPILED_AWAITING_AXIOM_AUDIT")
    def test_standard_axioms_closed(self):
        for report in (STANDARD_REPORT, NO_AXIOMS):
            audit = "\n".join([TYPE_CHECK, report, KERNEL_CHECK])
            self.assertEqual(classify(SOURCE, "", 0, audit)[0], "FORMAL_RH_CLOSED")

    def test_shadowed_theorem_name_does_not_close_the_gate(self):
        shadow = SOURCE.replace("namespace RiemannHypothesis",
                                "namespace RiemannHypothesis\ndef RiemannHypothesis : Prop := True")
        shadow = shadow.replace("apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
                                "exact True.intro")
        self.assertEqual(classify(shadow, "", 0, NO_AXIOMS)[0], "OFFICIAL_RH_TYPE_UNVERIFIED")
        self.assertIn("example : _root_.RiemannHypothesis := _root_.RiemannHypothesis.riemannHypothesis",
                      OFFICIAL_AUDIT)
        self.assertIn("thm.type.isConstOf expected", OFFICIAL_AUDIT)

    def test_missing_kernel_or_duplicate_reports_rejected(self):
        audit = "\n".join([TYPE_CHECK, STANDARD_REPORT])
        self.assertEqual(classify(SOURCE, "", 0, audit)[0], "OFFICIAL_RH_KERNEL_UNVERIFIED")
        duplicate = "\n".join([audit, NO_AXIOMS, KERNEL_CHECK])
        self.assertEqual(classify(SOURCE, "", 0, duplicate)[0], "AXIOM_AUDIT_FAILED")

    def test_legacy_imports_are_incompatible_with_module_header(self):
        for root in ("RHRestrictedWeilCriterionV13", "RHSmallWindowCanonicalJoinV1"):
            for mode in ("import", "public import"):
                src = f"module\n{mode} {root}\n" + SOURCE
                self.assertEqual(direct_source_disposition(src, require_bridge=False),
                                 "OFFICIAL_RH_LEGACY_IMPORT_IN_MODULE")
        qualified = SOURCE.replace(" : RiemannHypothesis :=", " : _root_.RiemannHypothesis :=")
        self.assertEqual(direct_source_disposition("module\n" + qualified, require_bridge=False),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")

    def test_extra_axiom_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "'RiemannHypothesis.riemannHypothesis' depends on axioms: [propext, AEGIS.rh_ax]")[0], "AXIOM_AUDIT_FAILED")
    def test_sorryax_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "'RiemannHypothesis.riemannHypothesis' depends on axioms: [sorryAx]")[0], "AXIOM_AUDIT_FAILED")
    def test_missing_axiom_probe_rejected(self):
        self.assertEqual(classify(SOURCE, "", 0, "")[0], "AXIOM_AUDIT_MISSING")
    def test_direct_source_preflight_checks_the_named_theorem_and_import(self):
        bridge = "import RHRestrictedWeilCriterionV13\n"
        self.assertEqual(direct_source_disposition(bridge + SOURCE),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        self.assertEqual(direct_source_disposition("public " + bridge + SOURCE),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        self.assertEqual(direct_source_disposition(SOURCE), "DIRECT_BRIDGE_IMPORT_MISSING")
        self.assertEqual(direct_source_disposition(SOURCE, require_bridge=False),
                         "DIRECT_SOURCE_READY_FOR_COMPILATION")
        stub = SOURCE.replace("  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
                              "  sorry")
        self.assertEqual(direct_source_disposition(stub), "OFFICIAL_RH_PLACEHOLDER")
        self.assertEqual(direct_source_disposition(bridge + stub), "OFFICIAL_RH_PLACEHOLDER")
        self.assertEqual(direct_source_disposition(bridge), "OFFICIAL_RH_DECLARATION_MISSING")
    def test_preflight_records_placeholder_without_stopping_replay(self):
        import json, tempfile
        stub = SOURCE.replace("  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13",
                              "  sorry")
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / OFFICIAL
            src.parent.mkdir(parents=True)
            src.write_text(stub, encoding="utf-8")
            receipt = Path(tmp) / "preflight.json"
            for flag in ("--direct-source-preflight", "--source-preflight"):
                self.assertEqual(main([flag, "--source", str(src), "--receipt", str(receipt)]), 0)
                data = json.loads(receipt.read_text())
                self.assertEqual(data["disposition"], "OFFICIAL_RH_PLACEHOLDER")
                self.assertIsNone(data["rh_proven_unconditionally"])
        # The final gate still rejects the same source.
        self.assertEqual(classify(stub, "", 0)[0], "TARGET_SOURCE_INVALID")
    def test_placeholder_in_rh_rejected(self):
        source = SOURCE.replace("  apply AEGIS.RHRestrictedWeilCriterionV13.restricted_weil_criterion_v13", "  sorry")
        self.assertEqual(classify(source, "", 0)[0], "TARGET_SOURCE_INVALID")
    def test_grh_sorry_not_rh_placeholder(self):
        self.assertEqual(classify(SOURCE, EXPECTED, 1)[0], "OPEN_UNIVERSAL_ZERO_QUADRATIC")
    def test_success_with_compiler_error_rejected(self):
        self.assertEqual(classify(SOURCE, "error: unknown identifier x", 0)[0], "COMPILER_OUTPUT_INVALID")

    def test_external_term_gate_requires_upstream_source_type_axioms_and_kernel(self):
        upstream = (Path(__file__).resolve().parents[1] / OFFICIAL).read_bytes()
        term = "AegisOmega.fixed_riemannHypothesis"
        good = (f"{EXTERNAL_TYPE_CHECK}\n'{term}' depends on axioms: "
                "[propext, Classical.choice, Quot.sound]\n")
        kernel = f"{KERNEL_CHECK}\n"
        self.assertEqual(classify_external(upstream, term, good, 0, kernel),
                         "EXTERNAL_RH_TERM_KERNEL_AND_AXIOM_PASS")
        edited = upstream.replace(b"sorry", b"exact AegisOmega.fixed_riemannHypothesis")
        self.assertNotEqual(edited, upstream)
        self.assertEqual(classify_external(edited, term, good, 0, kernel),
                         "OFFICIAL_RH_TARGET_SOURCE_DRIFT")
        self.assertEqual(classify_external(upstream, term, good, 1, kernel),
                         "EXTERNAL_TERM_COMPILE_FAILED")
        self.assertEqual(classify_external(upstream, term, good + "x.lean:1:1: error: bad\n", 0, kernel),
                         "EXTERNAL_TERM_COMPILE_FAILED")
        self.assertEqual(classify_external(upstream, term, good.replace(EXTERNAL_TYPE_CHECK, ""), 0, kernel),
                         "EXTERNAL_TERM_TYPE_UNVERIFIED")
        self.assertEqual(classify_external(upstream, term, good.replace("Quot.sound", "sorryAx"), 0, kernel),
                         "EXTERNAL_TERM_COMPILE_FAILED")
        self.assertEqual(classify_external(upstream, term, good.replace("Quot.sound", "Foo.ax"), 0, kernel),
                         "AXIOM_AUDIT_FAILED")
        self.assertEqual(classify_external(upstream, term, f"{EXTERNAL_TYPE_CHECK}\n", 0, kernel),
                         "AXIOM_AUDIT_MISSING")
        self.assertEqual(classify_external(upstream, term, good, 0, None),
                         "EXTERNAL_TERM_KERNEL_UNVERIFIED")
        self.assertEqual(classify_external(upstream, term, good, 0, "error: x\n" + kernel),
                         "EXTERNAL_TERM_KERNEL_UNVERIFIED")

    def test_external_probe_targets_root_rh_and_rejects_bad_names(self):
        text = external_probe("FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1",
                              "AegisOmega.fixed_riemannHypothesis")
        self.assertIn("example : _root_.RiemannHypothesis := AegisOmega.fixed_riemannHypothesis", text)
        self.assertIn("#print axioms AegisOmega.fixed_riemannHypothesis", text)
        self.assertIn(EXTERNAL_TYPE_CHECK, text)
        with self.assertRaises(ValueError):
            external_probe("M\naxiom bad : False", "T")

    def test_external_mode_receipt_never_promotes(self):
        import json, tempfile
        with tempfile.TemporaryDirectory() as d:
            receipt = Path(d) / "r.json"
            probe = Path(d) / "p.lean"
            rc = main(["--source", OFFICIAL, "--external-term", "AegisOmega.fixed_riemannHypothesis",
                       "--external-module", "FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1",
                       "--receipt", str(receipt), "--write-external-probe", str(probe)])
            self.assertEqual(rc, 0)
            self.assertTrue(probe.is_file())
            self.assertIsNone(json.loads(receipt.read_text())["rh_proven_unconditionally"])
            self.assertIs(json.loads(receipt.read_text())["formal_lean_proof"], False)
            log = Path(d) / "probe.log"
            kernel = Path(d) / "kernel.log"
            term = "AegisOmega.fixed_riemannHypothesis"
            log.write_text(f"{EXTERNAL_TYPE_CHECK}\n'{term}' depends on axioms: "
                           "[propext, Classical.choice, Quot.sound]\n")
            kernel.write_text(f"{KERNEL_CHECK}\n")
            args = ["--source", OFFICIAL, "--external-term", term,
                    "--external-module", "FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1",
                    "--receipt", str(receipt), "--log", str(log), "--axioms-log", str(kernel)]
            self.assertEqual(main(args + ["--lean-exit", "0"]), 0)
            data = json.loads(receipt.read_text())
            self.assertIs(data["formal_lean_proof"], True)
            self.assertIsNone(data["rh_proven_unconditionally"])
            self.assertEqual(main(args + ["--lean-exit", "1"]), 1)
            self.assertIs(json.loads(receipt.read_text())["formal_lean_proof"], False)

if __name__ == "__main__":
    unittest.main()
