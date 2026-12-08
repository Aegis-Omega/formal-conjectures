"""Test the real build/check/audit scheduler with a simulated compiler."""
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import build_closure as bc
import closure_integrity as ci


class SchedulerTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.args = SimpleNamespace(src=str(self.root), olean=str(self.root),
                                    lean_path=[], select=None, shard=None, j=2, module=None)
        (self.root / 'order.txt').write_text('A\nB\nC\nD\n')
        for m, dep in [('A', ''), ('B', 'import A\n'), ('C', 'import B\n'), ('D', '')]:
            (self.root / (m + '.lean')).write_text(dep + '-- source\n')
        self.compiled = []
        self.checked = []
        self.bad = None
        self.context = {'fingerprint': 'environment-a'}
        self.context_patch = patch.object(ci, 'external_context', side_effect=lambda *a: self.context)
        self.context_patch.start()
        self.addCleanup(self.context_patch.stop)
        self.missing = None
        self.proc = patch.object(bc.subprocess, 'run', side_effect=self.process)
        self.proc.start()
        self.addCleanup(self.proc.stop)

    def process(self, cmd, **kwargs):
        if cmd[0] == 'leanchecker':
            self.checked.append(cmd)
            return subprocess.CompletedProcess(cmd, 0, '')
        self.assertEqual(cmd[0], 'lean')
        self.assertIn('--trust=0', cmd)
        o = Path(cmd[cmd.index('-o') + 1])
        self.compiled.append(o.stem)
        if o.stem != self.missing:
            o.write_bytes(Path(cmd[-1]).read_bytes() + b' compiled')
            Path(str(o) + '.private').write_text('private ' + o.stem)
        return subprocess.CompletedProcess(cmd, int(o.stem == self.bad),
                                           f"'{o.stem}.thm' depends on axioms: [propext]\n")

    def test_rebuild_only_affected_subgraph(self):
        self.assertEqual(bc.build(self.args), 0)
        self.assertCountEqual(self.compiled, ['A', 'B', 'C', 'D'])
        self.compiled.clear()
        self.assertEqual(bc.build(self.args), 0)
        self.assertEqual(self.compiled, [])
        (self.root / 'A.lean').write_text('-- changed A\n')
        self.assertEqual(bc.build(self.args), 0)
        self.assertCountEqual(self.compiled, ['A', 'B', 'C'])
        self.assertEqual(bc.audit(self.args), 0)

    def test_external_context_change_rebuilds_all(self):
        self.assertEqual(bc.build(self.args), 0)
        self.compiled.clear()
        self.context = {'fingerprint': 'environment-b'}
        self.assertEqual(bc.audit(self.args), 1)
        self.args.module = 'C'
        self.assertEqual(bc.check(self.args), 1)
        self.assertEqual(self.checked, [])
        self.assertEqual(bc.build(self.args), 0)
        self.assertCountEqual(self.compiled, ['A', 'B', 'C', 'D'])

    def test_external_context_change_during_build(self):
        initial = self.process
        def changed(cmd, **kwargs):
            result = initial(cmd, **kwargs)
            self.context = {'fingerprint': 'changed-during-build'}
            return result
        self.proc.stop()
        self.proc = patch.object(bc.subprocess, 'run', side_effect=changed)
        self.proc.start()
        self.addCleanup(self.proc.stop)
        self.assertEqual(bc.build(self.args), 1)
        self.assertFalse(list(self.root.glob('*.stamp')))

    def test_external_context_change_during_check(self):
        self.assertEqual(bc.build(self.args), 0)
        initial = self.process
        def changed(cmd, **kwargs):
            result = initial(cmd, **kwargs)
            self.context = {'fingerprint': 'changed-during-check'}
            return result
        self.proc.stop()
        self.proc = patch.object(bc.subprocess, 'run', side_effect=changed)
        self.proc.start()
        self.addCleanup(self.proc.stop)
        self.args.module = 'C'
        self.assertEqual(bc.check(self.args), 1)

    def test_stale_import_blocks_partial_build(self):
        self.assertEqual(bc.build(self.args), 0)
        (self.root / 'A.olean').write_text('corrupted')
        self.compiled.clear()
        self.args.select = '^C$'
        self.assertEqual(bc.build(self.args), 1)
        self.assertEqual(self.compiled, [])

    def test_check_and_audit_refuse_stale_objects(self):
        self.assertEqual(bc.build(self.args), 0)
        self.args.module = 'C'
        self.assertEqual(bc.check(self.args), 0)
        self.assertEqual(self.checked, [['leanchecker', '--fresh', 'C']])
        (self.root / 'A.olean.private').write_text('corrupt')
        self.checked.clear()
        self.assertEqual(bc.check(self.args), 1)
        self.assertEqual(self.checked, [])
        self.assertEqual(bc.audit(self.args), 1)

    def test_failed_compilation_clears_old_success(self):
        self.assertEqual(bc.build(self.args), 0)
        self.bad = 'B'
        (self.root / 'B.lean').write_text('import A\n-- changed\n')
        self.assertEqual(bc.build(self.args), 1)
        for ext in ('.stamp', '.olean', '.olean.private', ci.RECEIPT):
            self.assertFalse((self.root / ('B' + ext)).exists())
        self.assertEqual(bc.Closure(self.root, self.root).fresh_set(), {'A', 'D'})

    def test_zero_exit_without_object_is_failure(self):
        self.missing = 'A'
        self.assertEqual(bc.build(self.args), 1)
        self.assertFalse((self.root / 'A.stamp').exists())

    def test_empty_or_invalid_selection(self):
        self.args.select = '^Z$'
        with self.assertRaisesRegex(ValueError, 'EMPTY_SELECTION'):
            bc.build(self.args)
        self.args.select = None
        self.args.shard = '8/8'
        with self.assertRaisesRegex(ValueError, 'INVALID_SHARD'):
            bc.build(self.args)
        self.assertEqual(self.compiled, [])

    def test_non_topological_order(self):
        (self.root / 'order.txt').write_text('B\nA\nC\nD\n')
        with self.assertRaisesRegex(ValueError, 'NON_TOPOLOGICAL_ORDER'):
            bc.build(self.args)
        self.assertEqual(self.compiled, [])


if __name__ == '__main__':
    unittest.main()
