#!/usr/bin/env python3
"""Offline receipt/transport regressions. Synthetic object bytes, NOT Lean proofs."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import krein_receipts as kr


def write(p, data):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(data if isinstance(data, bytes) else data.encode())


def fake_log(core, batches):
    return ''.join(''.join(f'LEANCHECKER {m} rc=0\n' for m in mods)
                   + f'LEANCHECK selected={len(mods)} failed=0\n' for mods in (core, batches))


class ReceiptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        cls.base = Path(cls.tmp.name)
        cls.sources = cls.base / 'sources'
        cls.sources.mkdir()
        cls.core = [f'Core.Module{i:03}' for i in range(133)]
        cls.batches = sorted(kr.EXPECTED_BATCHES)
        cls.final = 'research.rh.krein_reflective_v1.RHKreinAllCellsV1'
        order = cls.core + cls.batches + [cls.final]
        rows = []
        for m in order:
            p = cls.sources / kr.path_for(m, '.lean')
            write(p, f'-- synthetic {m}\n')
            rows.append(dict(module=m, carrier='test', origin='ignored', origin_sha256=kr.digest(p), import_rewrites={}))
        write(cls.sources / 'order.txt', '\n'.join(order) + '\n')
        write(cls.sources / 'closure.json', json.dumps(rows))
        cls.graph = kr.load_graph(cls.sources)
        cls.context = dict(HEAD_SHA='a'*40, GITHUB_RUN_ID='123', GITHUB_RUN_ATTEMPT='1',
                           MATHLIB_SHA='b'*40, LEAN_TOOLCHAIN='test', LI_CRITERION_SHA='c'*40,
                           FACTORIZATION_SOURCE_BLOB='d'*40)
        cls.imports = {'lean': 'fake lean', 'roots': [{'count': 5, 'sha256': 'e'*64}]}
        cls.shards = cls.base / 'shards'; cls.shards.mkdir()
        cls.built = cls.base / 'built'; shutil.copytree(cls.sources, cls.built)
        for m in cls.core + cls.batches:
            write(cls.built / kr.path_for(m, '.olean'), 'object:'+m)
            write(cls.built / kr.path_for(m, '.olean.private'), 'private:'+m)
            write(cls.built / kr.path_for(m, '.olean.build.json'), 'synthetic build receipt:'+m)
            write(cls.built / kr.path_for(m, '.stamp'), cls.graph['sources'][m]+'\n')
            write(cls.built / kr.path_for(m, '.log'), f"'{m}.thm' depends on axioms: [propext]\n")
        for i in range(8):
            core, batches = kr.selected(cls.graph, i, 8)
            before = {m: kr.object_record(cls.built, m, cls.graph['sources'][m]) for m in cls.core + batches}
            kr.emit(cls.built, cls.shards / f'shard-{i}', cls.graph, i, 8, cls.context,
                    cls.imports, fake_log(core, batches), before)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name) / 'src'
        self.incoming = Path(self.temp.name) / 'shards'
        shutil.copytree(self.sources, self.root)
        shutil.copytree(self.shards, self.incoming)

    def tearDown(self):
        self.temp.cleanup()

    def modify(self, shard, action):
        p = self.incoming / f'shard-{shard}' / 'receipt.json'
        data = json.loads(p.read_text()); action(data); p.write_text(json.dumps(data))

    def install(self):
        kr.install(self.root, self.incoming, kr.load_graph(self.root), 8, self.context, self.imports)

    def rejected(self, pattern):
        with self.assertRaisesRegex((ValueError, KeyError, OSError, TypeError), pattern):
            self.install()
        self.assertEqual(list(self.root.rglob('*.olean')), [], 'no partial install on validation error')

    def test_01_success_full_353_module_partition(self):
        self.install()
        self.assertEqual(len(list(self.root.rglob('*.olean'))), 352)
        self.assertEqual(len(list(self.root.rglob('*.olean.private'))), 352)
        self.assertEqual(len(list(self.root.rglob('*.olean.build.json'))), 352)
        self.assertFalse((self.root / kr.path_for(self.final, '.olean')).exists())
        for m in self.core + self.batches:
            self.assertEqual(kr.digest(self.root / kr.path_for(m, '.olean')), kr.digest(self.built / kr.path_for(m, '.olean')))

    def test_02_wrong_head(self):
        self.modify(1, lambda r: r['context'].__setitem__('HEAD_SHA', 'f'*40)); self.rejected('SHARD_CONTEXT')

    def test_03_wrong_attempt(self):
        self.modify(1, lambda r: r['context'].__setitem__('GITHUB_RUN_ATTEMPT', '2')); self.rejected('SHARD_CONTEXT')

    def test_04_wrong_run(self):
        self.modify(1, lambda r: r['context'].__setitem__('GITHUB_RUN_ID', '456')); self.rejected('SHARD_CONTEXT')

    def test_05_import_binary_drift(self):
        self.modify(7, lambda r: r['imports']['roots'][0].__setitem__('sha256', 'f'*64)); self.rejected('SHARD_CONTEXT')

    def test_06_missing_coverage(self):
        self.modify(5, lambda r: r['checked'].pop()); self.rejected('SHARD_CHECK_SET')

    def test_07_duplicate_coverage(self):
        self.modify(5, lambda r: r['checked'].append(r['checked'][0])); self.rejected('SHARD_CHECK_SET')

    def test_08_core_olean_drift(self):
        m = self.core[0]
        self.modify(7, lambda r: r['records'][m]['files'].__setitem__(kr.path_for(m, '.olean'), 'f'*64)); self.rejected('CROSS_SHARD_CORE_OBJECT_DRIFT')

    def test_09_core_private_part_drift(self):
        m = self.core[0]
        self.modify(7, lambda r: r['records'][m]['files'].pop(kr.path_for(m, '.olean.private'))); self.rejected('CROSS_SHARD_CORE_OBJECT_DRIFT')

    def test_10_bad_batch_object(self):
        write(self.incoming/'shard-0'/kr.path_for(self.batches[0], '.olean'), 'tampered'); self.rejected('TRANSFER_HASH')

    def test_11_bad_batch_private_part(self):
        write(self.incoming/'shard-0'/kr.path_for(self.batches[0], '.olean.private'), 'tampered'); self.rejected('TRANSFER_HASH')

    def test_12_extra_file(self):
        write(self.incoming/'shard-0'/'surprise.olean', 'extra'); self.rejected('TRANSFER_FILE_SET')

    def test_13_missing_file(self):
        (self.incoming/'shard-0'/kr.path_for(self.batches[0], '.olean')).unlink(); self.rejected('MISSING_FILE')

    def test_14_modified_source(self):
        write(self.root/kr.path_for(self.core[0], '.lean'), 'changed'); self.rejected('SHARD_CONTEXT')

    def test_15_failed_checker_even_with_rehashed_log(self):
        p=self.incoming/'shard-0'/'checker.log'; p.write_text(p.read_text().replace('rc=0','rc=1',1))
        self.modify(0,lambda r:r.__setitem__('checker_log_sha256',kr.digest(p))); self.rejected('CHECKER_COVERAGE')

    def test_16_bad_checker_summary(self):
        p=self.incoming/'shard-0'/'checker.log'; p.write_text(p.read_text().replace('failed=0','failed=1',1))
        self.modify(0,lambda r:r.__setitem__('checker_log_sha256',kr.digest(p))); self.rejected('CHECKER_SUMMARY')

    def test_17_stale_stamp_even_with_rehashed_receipt(self):
        m=self.batches[0]; rel=kr.path_for(m,'.stamp'); p=self.incoming/'shard-0'/rel
        write(p,'0'*64+'\n'); self.modify(0,lambda r:r['records'][m]['files'].__setitem__(rel,kr.digest(p)))
        self.rejected('TRANSFER_STAMP')

    def test_18_escape_transfer_path(self):
        m=self.batches[0]; self.modify(0,lambda r:r['records'][m]['files'].__setitem__('../outside','f'*64)); self.rejected('INVALID_OBJECT_PATH')

    def test_19_missing_shard(self):
        shutil.rmtree(self.incoming/'shard-7'); self.rejected('receipt.json')

    def test_20_duplicate_order(self):
        p=self.root/'order.txt'; p.write_text(p.read_text()+self.core[0]+'\n'); self.rejected('DUPLICATE_OR_EMPTY_ORDER')

    def test_21_wrong_batch_set(self):
        p=self.root/'order.txt'; p.write_text(p.read_text().replace(self.batches[0]+'\n',''))
        q=self.root/'closure.json'; rows=json.loads(q.read_text()); q.write_text(json.dumps([r for r in rows if r['module']!=self.batches[0]]))
        self.rejected('BATCH_SET_MISMATCH')

    def test_22_checker_process_nonzero(self):
        p=subprocess.CompletedProcess([],1,stdout='failure')
        with patch.object(kr.subprocess,'run',return_value=p):
            with self.assertRaisesRegex(ValueError,'CHECKER_COMMAND_FAILED'):
                kr.checked_log(self.built,0,8,2,self.graph)

    def test_23_object_changed_during_check(self):
        before={m:kr.object_record(self.built,m,self.graph['sources'][m]) for m in self.core+self.batches[::8]}
        before[self.core[0]]['files'][kr.path_for(self.core[0],'.olean')]='f'*64
        core,batches=kr.selected(self.graph,0,8)
        with self.assertRaisesRegex(ValueError,'OBJECT_CHANGED_DURING_CHECK'):
            kr.emit(self.built,Path(self.temp.name)/'new',self.graph,0,8,self.context,self.imports,fake_log(core,batches),before)

    def test_24_local_git_transport(self):
        # Real Git object/ref transport, no network and no writes to GitHub.
        remote=Path(self.temp.name)/'remote.git'; fetched=Path(self.temp.name)/'fetched'; fetched.mkdir()
        def git(*args): return subprocess.run(['git',*map(str,args)],check=True,capture_output=True,text=True)
        git('init','--bare','-q',remote)
        for i in range(8):
            src=self.incoming/f'shard-{i}'; dst=fetched/f'shard-{i}'; ref=f'refs/ci/krein-replay/123/1/{i}'
            git('-C',src,'init','-q'); git('-C',src,'add','-A'); git('-C',src,'-c','commit.gpgsign=false','-c','user.name=ci','-c','user.email=ci@invalid','commit','--allow-empty','-qm','receipt'); git('-C',src,'push','-q',remote,f'HEAD:{ref}')
            git('init','-q',dst); git('-C',dst,'fetch','-q',remote,ref); git('-C',dst,'checkout','-q','--detach','FETCH_HEAD')
        kr.install(self.root,fetched,self.graph,8,self.context,self.imports)
        self.assertEqual(len(list(self.root.rglob('*.olean'))),352)

    def test_25_graph_ignores_only_absolute_origin_path(self):
        p=self.root/'closure.json'; rows=json.loads(p.read_text()); rows[0]['origin']='/different/runner/path'; p.write_text(json.dumps(rows))
        self.assertEqual(kr.load_graph(self.root)['graph'],self.graph['graph'])
        rows[0]['origin_sha256']='f'*64;p.write_text(json.dumps(rows));self.rejected('SHARD_CONTEXT')

    def test_26_existing_destination_is_not_overwritten(self):
        p=self.root/kr.path_for(self.core[0],'.olean');write(p,'existing')
        with self.assertRaisesRegex(ValueError,'DESTINATION_NOT_CLEAN'):
            self.install()
        self.assertEqual(p.read_text(),'existing')

    def test_27_external_import_fingerprint(self):
        ext=Path(self.temp.name)/'external';sysroot=Path(self.temp.name)/'sysroot'
        write(ext/'Lib/A.olean','a');write(sysroot/'lib/lean/Init.olean','init')
        write(sysroot/'bin/lean','lean');write(sysroot/'bin/leanchecker','checker')
        def command(args,**kwargs):
            return str(sysroot)+'\n' if args[-1]=='--print-prefix' else 'Lean fake\n'
        with patch.dict(kr.os.environ,{'LEAN_PATH':str(ext)}),patch.object(kr.subprocess,'check_output',side_effect=command),patch.object(kr.integrity.shutil,'which',side_effect=lambda name, **kw: str(sysroot/'bin'/name)):
            before=kr.external_context(self.root);write(ext/'Lib/A.olean.private','part');after=kr.external_context(self.root)
        self.assertNotEqual(before,after)


    def test_28_build_receipt_transport_tamper(self):
        m = self.graph['core'][0]
        write(self.incoming / 'shard-0' / kr.path_for(m, '.olean.build.json'), 'tampered')
        self.rejected('TRANSFER_HASH_MISMATCH')


if __name__=='__main__':unittest.main(verbosity=2)
