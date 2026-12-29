"""Check the header reader used by both the import gate and the build scheduler."""
import unittest

from resolve_closure import header_imports


class ImportModifiers(unittest.TestCase):
    def test_all_preserves_target_and_following_edges(self):
        self.assertEqual(header_imports("""
            module
            public import FormalConjecturesUtil.AegisQ20.Lib.General.Topology
            import all Mathlib.NumberTheory.Padics.Measure.Basic
            import Missing.AfterAll
            def firstCommand := 0
        """), [
            "FormalConjecturesUtil.AegisQ20.Lib.General.Topology",
            "Mathlib.NumberTheory.Padics.Measure.Basic",
            "Missing.AfterAll",
        ])

    def test_all_does_not_mask_an_unresolved_module(self):
        self.assertEqual(header_imports("module\nimport all Missing.Dependency\n"),
                         ["Missing.Dependency"])

    def test_existing_modifiers_and_identifiers(self):
        self.assertEqual(header_imports("""
            module
            /- import all Ignored -/
            public meta import A.B
            import runtime C.D
            import allocation.E
            import «all».F
        """), ["A.B", "C.D", "allocation.E", "all.F"])
