"""Offline cache invalidation tests; no Lean execution is implied."""
from pathlib import Path
import tempfile
import unittest

import closure_integrity as ci


class Closure:
    def __init__(self, root):
        self.root = self.olean = root
        self.context = 'context-a'
        self.order = ['A', 'B', 'C', 'D']
        self.deps = {'A': [], 'B': ['A'], 'C': ['B'], 'D': []}
        for m in self.order:
            self.path(m).write_text('source ' + m)

    def path(self, m):
        return self.root / (m + '.lean')

    def out(self, m, ext):
        return self.root / (m + ext)

    def compile(self, m):
        before = ci.inputs(self, m)
        ci.invalidate(self, m)
        self.out(m, '.olean').write_text('object ' + m)
        self.out(m, '.olean.private').write_text('private ' + m)
        self.out(m, '.log').write_text('checked ' + m)
        ci.seal(self, m, before)


class IntegrityTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.c = Closure(Path(self.tmp.name))
        for m in self.c.order:
            self.c.compile(m)

    def assertFresh(self, *names):
        self.assertEqual(ci.fresh_set(self.c), set(names))

    def test_clean(self):
        self.assertFresh('A', 'B', 'C', 'D')

    def test_context_change_invalidates_all(self):
        self.c.context = 'context-b'
        self.assertFresh()

    def test_source_change_propagates(self):
        self.c.path('A').write_text('new source')
        self.assertFresh('D')

    def test_changed_object(self):
        self.c.out('A', '.olean').write_text('corrupted')
        self.assertFresh('D')

    def test_changed_private_part(self):
        self.c.out('B', '.olean.private').write_text('corrupted')
        self.assertFresh('A', 'D')

    def test_missing_private_part(self):
        self.c.out('B', '.olean.private').unlink()
        self.assertFresh('A', 'D')

    def test_unexpected_server_part(self):
        self.c.out('B', '.olean.server').write_text('unexpected')
        self.assertFresh('A', 'D')

    def test_changed_log(self):
        self.c.out('B', '.log').write_text('forged audit')
        self.assertFresh('A', 'D')

    def test_legacy_stamp_is_not_a_receipt(self):
        self.c.out('A', ci.RECEIPT).unlink()
        self.assertFresh('D')

    def test_corrupt_receipt(self):
        self.c.out('A', ci.RECEIPT).write_text('{bad')
        self.assertFresh('D')

    def test_failure_clears_evidence(self):
        ci.invalidate(self.c, 'B')
        self.assertFresh('A', 'D')
        self.assertFalse(self.c.out('B', '.stamp').exists())
        self.assertFalse(self.c.out('B', '.olean.private').exists())

    def test_changed_dependency_during_build(self):
        before = ci.inputs(self.c, 'B')
        ci.invalidate(self.c, 'B')
        self.c.out('B', '.olean').write_text('object B')
        self.c.out('A', '.olean').write_text('changed during build')
        with self.assertRaisesRegex(ValueError, 'BUILD_INPUT_CHANGED'):
            ci.seal(self.c, 'B', before)
        self.assertFalse(self.c.out('B', '.stamp').exists())

    def test_rebuilt_dependency_requires_new_consumer(self):
        self.c.path('A').write_text('new A')
        self.c.compile('A')
        # Simulate a different compiled body despite the same module name.
        self.c.out('A', '.olean').write_text('new compiled A')
        ci.seal(self.c, 'A', ci.inputs(self.c, 'A'))
        self.assertFresh('A', 'D')
        self.c.compile('B')
        self.c.compile('C')
        self.assertFresh('A', 'B', 'C', 'D')

    def test_symlink_object_rejected(self):
        p = self.c.out('B', '.olean')
        p.unlink()
        p.symlink_to(self.c.out('D', '.olean'))
        self.assertFresh('A', 'D')


if __name__ == '__main__':
    unittest.main()
