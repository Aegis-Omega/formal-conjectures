#!/usr/bin/env python3
"""Bind each Krein checker shard to exact source, object and import bytes.

No proof changes. A successful install means the project closure was checked
module-by-module against identical import objects. It does NOT mean --fresh
succeeded; the workflow must run that separately and require exit zero.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

SCHEMA = 'aegis.krein.checked-shard.v1'
BATCH = r'^RHKreinCellBatch[0-9]{4}$'
FINAL = r'(^|\.)RHKreinAllCellsV1$'
CORE = r'^(?!RHKreinCellBatch[0-9]{4}$)(?!.*RHKreinAllCellsV1$)'
MODULE = re.compile(r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*\Z")
DIGEST = re.compile(r'[0-9a-f]{64}\Z')
IMPORT_SUFFIXES = ('.olean', '.olean.server', '.olean.private')
EXPECTED_BATCHES = {f'RHKreinCellBatch{i:04d}' for i in range(15, 2199, 10)}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    require(path.is_file(), f'MISSING_FILE {path}')
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def canonical_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def path_for(module, suffix):
    require(isinstance(module, str) and MODULE.fullmatch(module), f'INVALID_MODULE {module!r}')
    return module.replace('.', '/') + suffix


def load_graph(root):
    order = (root / 'order.txt').read_text().split()
    require(order and len(order) == len(set(order)), 'DUPLICATE_OR_EMPTY_ORDER')
    sources = {m: digest(root / path_for(m, '.lean')) for m in order}
    manifest = json.loads((root / 'closure.json').read_text())
    require([row['module'] for row in manifest] == order, 'CLOSURE_ORDER_MISMATCH')
    # Generated origin paths can be absolute; bind to source bytes and the
    # resolver's carrier, original digest and import rewrites, not runner paths.
    origins = [{k: row[k] for k in ('module', 'carrier', 'origin_sha256', 'import_rewrites')}
               for row in manifest]
    require(all(DIGEST.fullmatch(row['origin_sha256']) for row in origins), 'INVALID_ORIGIN_DIGEST')
    core = [m for m in order if re.search(CORE, m)]
    batches = [m for m in order if re.search(BATCH, m)]
    final = [m for m in order if re.search(FINAL, m)]
    require(set(batches) == EXPECTED_BATCHES, 'BATCH_SET_MISMATCH')
    require(core and len(final) == 1 and order[-1] == final[0], 'FINAL_ASSEMBLY_MISMATCH')
    require(len(core) + len(batches) + len(final) == len(order), 'PARTITION_MISMATCH')
    return dict(order=order, sources=sources, core=core, batches=batches, final=final[0],
                graph=canonical_hash(dict(order=order, sources=sources, origins=origins)))


def run_context():
    keys = ('HEAD_SHA', 'GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'MATHLIB_SHA',
            'LEAN_TOOLCHAIN', 'LI_CRITERION_SHA', 'FACTORIZATION_SOURCE_BLOB')
    ctx = {k: os.environ.get(k, '') for k in keys}
    require(all(ctx.values()), 'MISSING_RUN_CONTEXT')
    require(subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip() == ctx['HEAD_SHA'],
            'HEAD_MISMATCH')
    return ctx


def external_context(root):
    """Fingerprint import roots in their effective search order, including sysroot.

    Lake env supplies the package roots; build_closure prepends the project
    closure. Hash .olean and companion parts, not absolute machine paths.
    """
    search = os.environ.get('LEAN_PATH', '').split(os.pathsep)
    require(all(search), 'MISSING_OR_EMPTY_LEAN_PATH')
    sysroot = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()) / 'lib' / 'lean'
    require(sysroot.is_dir(), 'MISSING_LEAN_SYSROOT')
    search.append(str(sysroot))
    result = []
    for entry in search:
        directory = Path(entry).resolve()
        require(not (directory == root.resolve() or directory in root.resolve().parents),
                f'IMPORT_ROOT_OVERLAPS_CLOSURE {directory}')
        rows = []
        for p in sorted(directory.rglob('*.olean*')):
            if p.is_file() and p.name.endswith(IMPORT_SUFFIXES):
                rows.append((p.relative_to(directory).as_posix(), digest(p)))
        result.append(dict(count=len(rows), sha256=canonical_hash(rows)))
    require(result[-1]['count'] > 0, 'EMPTY_SYSROOT_OBJECT_SET')
    return dict(lean=subprocess.check_output(['lean', '--version'], text=True).strip(), roots=result)


def object_record(root, module, source_hash):
    base = root / path_for(module, '.olean')
    paths = [base, root / path_for(module, '.stamp'), root / path_for(module, '.log')]
    paths += [p for p in sorted(base.parent.glob(base.name + '.*')) if p.is_file()]
    optional = root / path_for(module, '.ilean')
    if optional.is_file():
        paths.append(optional)
    stamp = root / path_for(module, '.stamp')
    require(stamp.is_file() and stamp.read_text().strip() == source_hash, f'STALE_STAMP {module}')
    require(digest(root / path_for(module, '.lean')) == source_hash, f'SOURCE_DRIFT {module}')
    return dict(source=source_hash,
                files={p.relative_to(root).as_posix(): digest(p) for p in paths})


def selected(graph, i, n):
    require(0 <= i < n and n > 0, 'INVALID_SHARD')
    a, b = graph['core'][i::n], graph['batches'][i::n]
    require(a and b, 'EMPTY_SHARD')
    return a, b


def validate_log(log, core, batches):
    expected = core + batches
    rows = re.findall(r'^LEANCHECKER ([^\s]+) rc=(-?\d+)\s*$', log, re.M)
    require(rows == [(m, '0') for m in expected], 'CHECKER_COVERAGE_OR_EXIT_MISMATCH')
    summary = re.findall(r'^LEANCHECK selected=(\d+) failed=(\d+)\s*$', log, re.M)
    require(summary == [(str(len(core)), '0'), (str(len(batches)), '0')], 'CHECKER_SUMMARY_MISMATCH')


def checked_log(root, i, n, jobs, graph):
    core, batches = selected(graph, i, n)
    output = []
    for pattern in (CORE, BATCH):
        cmd = [sys.executable, str(Path(__file__).with_name('build_closure.py')), 'check', str(root),
               '-j', str(jobs), '--select', pattern, '--shard', f'{i}/{n}']
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(p.stdout, end='', flush=True)
        require(p.returncode == 0, 'CHECKER_COMMAND_FAILED')
        output.append(p.stdout)
    log = '\n'.join(output)
    validate_log(log, core, batches)
    return log


def core_signature(record):
    return (record['source'], {p: h for p, h in record['files'].items()
                               if p.endswith(IMPORT_SUFFIXES)})


def emit(root, out, graph, i, n, context, imports, log, before):
    core, batches = selected(graph, i, n)
    validate_log(log, core, batches)
    all_local = graph['core'] + batches
    records = {m: object_record(root, m, graph['sources'][m]) for m in all_local}
    require(before == records, 'OBJECT_CHANGED_DURING_CHECK')
    require(not out.exists(), f'OUTPUT_ALREADY_EXISTS {out}')
    out.mkdir(parents=True)
    # Transfer each module once, from the shard that actually checked it.
    for m in core + batches:
        for rel in records[m]['files']:
            dst = out / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / rel, dst)
            require(digest(dst) == records[m]['files'][rel], f'TRANSFER_COPY_DRIFT {rel}')
    (out / 'checker.log').write_text(log)
    receipt = dict(schema=SCHEMA, context=context, imports=imports, graph=graph['graph'],
                   shard=i, shards=n, checked=core+batches, records=records,
                   checker_log_sha256=digest(out / 'checker.log'))
    (out / 'receipt.json').write_text(json.dumps(receipt, sort_keys=True, indent=1) + '\n')
    print(f'KREIN_SHARD_RECEIPT shard={i}/{n} checked={len(core)+len(batches)} graph={graph["graph"]}', flush=True)


def validate_record(record, module, source):
    require(set(record) == {'source', 'files'} and record['source'] == source, f'RECORD_SOURCE_MISMATCH {module}')
    files = record['files']
    require(isinstance(files, dict), f'INVALID_FILES {module}')
    base = path_for(module, '.olean')
    allowed = {base, path_for(module, '.stamp'), path_for(module, '.log'), path_for(module, '.ilean')}
    require({base, path_for(module, '.stamp'), path_for(module, '.log')} <= set(files), f'MISSING_OBJECT_PART {module}')
    for rel, h in files.items():
        require((rel in allowed or (rel.startswith(base + '.') and '/' not in rel[len(base)+1:] and '\\' not in rel))
                and isinstance(h, str) and DIGEST.fullmatch(h), f'INVALID_OBJECT_PATH_OR_HASH {rel!r}')


def install(root, shards_root, graph, n, context, imports):
    all_checked = set()
    cores = {}
    files = {}
    for i in range(n):
        directory = shards_root / f'shard-{i}'
        rec = json.loads((directory / 'receipt.json').read_text())
        core, batches = selected(graph, i, n)
        require(rec['schema'] == SCHEMA and rec['context'] == context and rec['imports'] == imports
                and rec['graph'] == graph['graph'] and rec['shard'] == i and rec['shards'] == n,
                f'SHARD_CONTEXT_MISMATCH {i}')
        require(rec['checked'] == core + batches, f'SHARD_CHECK_SET_MISMATCH {i}')
        require(not (all_checked & set(rec['checked'])), f'DUPLICATE_CHECKED_MODULE {i}')
        all_checked.update(rec['checked'])
        records = rec['records']
        require(set(records) == set(graph['core'] + batches), f'SHARD_OBJECT_SET_MISMATCH {i}')
        require(digest(directory / 'checker.log') == rec['checker_log_sha256'], f'CHECKER_LOG_HASH_MISMATCH {i}')
        validate_log((directory / 'checker.log').read_text(), core, batches)
        for m, record in records.items():
            validate_record(record, m, graph['sources'][m])
            if m in graph['core']:
                sig = core_signature(record)
                require(cores.setdefault(m, sig) == sig, f'CROSS_SHARD_CORE_OBJECT_DRIFT {m} shard={i}')
        expected = {'receipt.json', 'checker.log'}
        for m in rec['checked']:
            for rel, h in records[m]['files'].items():
                require(rel not in files, f'DUPLICATE_TRANSFER_PATH {rel}')
                p = directory / rel
                require(not p.is_symlink() and digest(p) == h, f'TRANSFER_HASH_MISMATCH {rel}')
                files[rel] = (p, h)
                expected.add(rel)
            require((directory / path_for(m, '.stamp')).read_text().strip() == graph['sources'][m],
                    f'TRANSFER_STAMP_MISMATCH {m}')
        actual = set()
        for p in directory.rglob('*'):
            rel = p.relative_to(directory)
            if rel.parts[0] == '.git':
                continue
            require(not p.is_symlink(), f'UNEXPECTED_SYMLINK {rel}')
            if p.is_file():
                actual.add(rel.as_posix())
        require(actual == expected, f'TRANSFER_FILE_SET_MISMATCH {i}')
    require(all_checked == set(graph['core'] + graph['batches']), 'INCOMPLETE_PROJECT_COVERAGE')
    require(all(not (root / rel).exists() for rel in files), 'DESTINATION_NOT_CLEAN')
    # Only install after checking every receipt and every byte.
    for rel, (p, h) in files.items():
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(p, dst)
        require(digest(dst) == h, f'INSTALLED_OBJECT_DRIFT {rel}')
    require(all(object_record(root, m, graph['sources'][m])['source'] == graph['sources'][m]
                for m in all_checked), 'INSTALLED_SOURCE_DRIFT')
    print(f'KREIN_RECEIPTS_VERIFIED checked={len(all_checked)} core={len(cores)} batches={len(graph["batches"])} '
          f'graph={graph["graph"]} fresh_environment=NOT_RUN', flush=True)


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest='command', required=True)
    a = sub.add_parser('produce'); a.add_argument('src', type=Path); a.add_argument('out', type=Path)
    a.add_argument('--shard', required=True); a.add_argument('-j', type=int, default=2)
    b = sub.add_parser('install'); b.add_argument('src', type=Path); b.add_argument('shards_root', type=Path)
    b.add_argument('--shards', required=True, type=int)
    args = p.parse_args()
    try:
        graph = load_graph(args.src)
        context = run_context()
        imports = external_context(args.src)
        if args.command == 'produce':
            i, n = map(int, args.shard.split('/'))
            _, batches = selected(graph, i, n)
            require(args.j > 0, 'INVALID_JOBS')
            before = {m: object_record(args.src, m, graph['sources'][m]) for m in graph['core'] + batches}
            log = checked_log(args.src, i, n, args.j, graph)
            require(external_context(args.src) == imports, 'EXTERNAL_OBJECT_CHANGED_DURING_CHECK')
            emit(args.src, args.out, graph, i, n, context, imports, log, before)
        else:
            require(args.shards > 0, 'INVALID_SHARDS')
            install(args.src, args.shards_root, graph, args.shards, context, imports)
    except (ValueError, KeyError, OSError, TypeError, subprocess.CalledProcessError) as error:
        print(f'KREIN_RECEIPT_FAIL {error}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    sys.exit(main())
