"""Exercise actual CLI subprocesses using small, explicitly synthetic Lean executables."""
from pathlib import Path
import json
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import os
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import build_closure as bc

import closure_integrity as ci

SCRIPT = Path(__file__).with_name('build_closure.py').resolve()
FAKE = r'''#!/bin/sh
set -eu
case "${1:-}" in
  --print-prefix) printf '%s\n' "$FAKE_PREFIX"; exit 0 ;;
  --version) printf '%s\n' 'Synthetic Lean for CLI regression'; exit 0 ;;
esac
if [ "${0##*/}" = leanchecker ]; then
  if [ "${MUTATE:-}" = check ]; then
    printf '%s' 'changed during checker' > "$MUTATION_TARGET"
  fi
  exit 0
fi
test "$1" = --trust=0
out=''
source=''
while [ "$#" -gt 0 ]; do
  if [ "$1" = -o ]; then shift; out="$1"; fi
  source="$1"
  shift
done
test -n "$out"
cat "$source" > "$out"
printf '%s' ' compiled' >> "$out"
printf '%s' 'synthetic private' > "$out.private"
if [ "${MUTATE:-}" = build ]; then
  printf '%s' 'changed during build' > "$MUTATION_TARGET"
fi
name="${out##*/}"
printf "'%s.probe' depends on axioms: [propext]\n" "${name%.olean}"
'''


class ContextCLI(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / 'src'
        self.src.mkdir()
        (self.src / 'order.txt').write_text('A\nB\n')
        (self.src / 'A.lean').write_text('import External\n-- synthetic\n')
        (self.src / 'B.lean').write_text('import A\n-- synthetic\n')
        self.prefix = self.root / 'lean'
        self.bin = self.prefix / 'bin'
        self.bin.mkdir(parents=True)
        for name in ('lean', 'leanchecker'):
            p = self.bin / name
            p.write_text(FAKE)
            p.chmod(0o755)
        (self.prefix / 'lib/lean').mkdir(parents=True)
        (self.prefix / 'lib/lean/Init.olean').write_bytes(b'synthetic core')
        self.ext = self.root / 'mathlib'
        self.ext.mkdir()
        self.obj = self.ext / 'External.olean'
        self.obj.write_bytes(b'synthetic external')
        self.li = self.root / 'li'
        self.li.mkdir()
        (self.li / 'Other.olean').write_bytes(b'synthetic other')
        self.env = dict(os.environ, PATH=str(self.bin) + os.pathsep + os.environ['PATH'],
                        LEAN_PATH=os.pathsep.join(map(str, (self.ext, self.li))),
                        FAKE_PREFIX=str(self.prefix), MUTATION_TARGET=str(self.obj))

    def cli(self, action, *args, rc=0, process=False):
        argv = [str(SCRIPT), action, str(self.src), *args]
        if process:
            p = subprocess.run([sys.executable, *argv], env=self.env,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            result, output = p.returncode, p.stdout
        else:
            stream = StringIO()
            with patch.dict(os.environ, self.env, clear=True), patch.object(sys, 'argv', argv), \
                    redirect_stdout(stream), redirect_stderr(stream):
                result = bc.main()
            output = stream.getvalue()
        self.assertEqual(result, rc, output)
        return output

    def test_cli_process_entrypoint(self):
        self.assertIn('todo=2', self.cli('build', process=True))
        self.obj.write_bytes(b'different external object')
        self.assertIn('STALE_CHECK_TARGET', self.cli('check', 'B', rc=1, process=True))

    def build(self):
        self.assertIn('todo=2', self.cli('build'))
        self.assertIn('todo=0', self.cli('build'))
        self.assertIn('failures=0', self.cli('audit'))
        self.assertIn('LEANCHECKER B rc=0', self.cli('check', 'B'))

    def test_changed_external_private_part(self):
        self.build()
        (self.ext / 'External.olean.private').write_bytes(b'new private part')
        self.assertIn('stale', self.cli('audit', rc=1))
        self.assertIn('STALE_CHECK_TARGET', self.cli('check', 'B', rc=1))
        self.assertIn('todo=2', self.cli('build'))

    def test_import_search_order_bound(self):
        self.build()
        self.env['LEAN_PATH'] = os.pathsep.join(map(str, (self.li, self.ext)))
        self.assertIn('STALE_CHECK_TARGET', self.cli('check', 'B', rc=1))

    def test_tool_binary_change_bound(self):
        self.build()
        with (self.bin / 'leanchecker').open('a') as f:
            f.write('\n# different executable bytes\n')
        self.assertIn('STALE_CHECK_TARGET', self.cli('check', 'B', rc=1))

    def test_mid_build_mutation_rejects_receipts(self):
        self.env['MUTATE'] = 'build'
        self.assertIn('BUILD_EXTERNAL_CONTEXT_CHANGED', self.cli('build', rc=1))
        self.assertFalse(list(self.src.glob('*.stamp')))
        self.assertFalse(list(self.src.glob('*' + ci.RECEIPT)))

    def test_mid_check_mutation_rejects_pass(self):
        self.build()
        self.env['MUTATE'] = 'check'
        out = self.cli('check', 'B', rc=1)
        self.assertIn('CHECK_INPUT_CHANGED', out)
        self.assertNotIn('LEANCHECKER B rc=0', out)

    def test_unknown_local_object_cannot_shadow_external(self):
        self.build()
        (self.src / 'External.olean').write_bytes(b'shadow external')
        self.assertIn('UNDECLARED_LOCAL_OBJECT', self.cli('check', 'B', rc=1))
        self.assertIn('UNDECLARED_LOCAL_OBJECT', self.cli('build', rc=1))

    def test_legacy_receipts_rebuild(self):
        self.build()
        for p in self.src.glob('*' + ci.RECEIPT):
            r = json.loads(p.read_text())
            r.pop('context')
            r['schema'] = 'aegis.closure-build.v2'
            p.write_text(json.dumps(r))
        self.assertIn('todo=2', self.cli('build'))

    def test_absent_root_becomes_present(self):
        missing = self.root / 'missing'
        self.env['LEAN_PATH'] += os.pathsep + str(missing)
        self.build()
        missing.mkdir()
        self.assertIn('STALE_CHECK_TARGET', self.cli('check', 'B', rc=1))

    def test_local_root_not_an_external_import(self):
        self.env['LEAN_PATH'] += os.pathsep + str(self.src)
        self.assertIn('IMPORT_ROOT_OVERLAPS_CLOSURE', self.cli('build', rc=1))

    def test_new_separate_output_root(self):
        output = self.root / 'objects'
        self.assertIn('todo=2', self.cli('build', '--olean', str(output)))
        self.assertIn('todo=0', self.cli('build', '--olean', str(output)))
        self.assertTrue((output / 'B.olean').is_file())

    def test_repeated_resolved_root_scanned_once_but_slots_preserved(self):
        sysroot = self.prefix / 'lib/lean'
        alias = self.root / 'sysroot-alias'
        alias.symlink_to(sysroot, target_is_directory=True)
        roots = [str(self.ext), str(sysroot), str(self.li), str(alias)]
        with patch.object(ci, 'walk_objects', wraps=ci.walk_objects) as walk:
            before = ci.external_context(self.src, self.env, roots)
            self.assertEqual(walk.call_count, 3)
        slots = before['roots']
        self.assertEqual(len(slots), 5)
        self.assertEqual(slots[1], slots[3])
        self.assertEqual(slots[1], slots[4])
        self.assertEqual(slots[1]['count'], 1)
        self.assertEqual(slots[1]['sha256'],
                         ci.canonical_hash([('Init.olean', ci.digest(sysroot / 'Init.olean'))]))
        self.assertNotEqual(slots[0], slots[2])
        reordered = ci.external_context(self.src, self.env, [roots[2], *roots[:2], roots[3]])
        self.assertNotEqual(ci.canonical_hash(before), ci.canonical_hash(reordered))
        (sysroot / 'Init.olean').write_bytes(b'changed core')
        after = ci.external_context(self.src, self.env, roots)
        self.assertNotEqual(before, after)
        self.assertEqual(after['roots'][1], after['roots'][4])

    def test_empty_search_entry_rejected(self):
        self.env['LEAN_PATH'] += os.pathsep
        self.assertIn('EMPTY_IMPORT_ROOT', self.cli('build', rc=1))


if __name__ == '__main__':
    unittest.main()
