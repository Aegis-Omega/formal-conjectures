#!/usr/bin/env python3
"""Restore the 868 digest-bound objects of run 47645691140 and list the modules to build.

Usage: prepare_base.py ASSETS RESTORED CODEX_TREE CK SRC_OUT LIST_OUT
"""
import hashlib, re, shutil, sys, tarfile
from pathlib import Path

assets, restored, codex, ck, src, lst = map(Path, sys.argv[1:7])
restored.mkdir(parents=True, exist_ok=True)
src.mkdir(parents=True, exist_ok=True)


def manifest(text):
    rows = [l.split() for l in text.splitlines() if l.strip()]
    out = {n: h for h, n in rows}
    assert len(out) == len(rows)
    return out


hashes = manifest((ck / 'release.sha256').read_text())
actual, expected = {}, {}
for name, sha in hashes.items():
    data = (assets / name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == sha, name
    with tarfile.open(assets / name, 'r:gz') as tar:
        for item in tar:
            if item.isfile() and item.name == 'final/OLEANS.sha256':
                expected = manifest(tar.extractfile(item).read().decode())
            if not item.isfile() or not item.name.endswith('.olean'):
                continue
            key = Path(item.name).name
            assert re.fullmatch(r'CvS[A-Za-z0-9_]+\.olean', key), key
            assert key not in actual, key
            blob = tar.extractfile(item).read()
            actual[key] = hashlib.sha256(blob).hexdigest()
            (restored / key).write_bytes(blob)
assert len(actual) == 868 and actual == expected, 'release objects'
print('restored 868 objects', flush=True)

order = []
for line in (codex / 'replay-order.tsv').read_text().splitlines():
    m, rel = line.split('\t')[:2]
    if not (restored / f'{m}.olean').exists():
        shutil.copyfile(codex / f'{rel}.src', src / f'{m}.lean')
        order.append(m)
    if m == 'CvSL138MatrixWitnessV1':
        break
for m in ('CvSL138CentreIntervalV1', 'CvSL138CentredTransferV1'):
    if m not in order:
        shutil.copyfile(codex / 'lean' / f'{m}.lean.src', src / f'{m}.lean')
        order.append(m)
shutil.copyfile(codex / 'hb' / 'CvSL138ChecksV1.lean.src', src / 'CvSL138ChecksV1.lean')
order.append('CvSL138ChecksV1')
for m in ('CvSL138CentreFastV1', 'CvSL138CentreRangeV1', 'CvSL138CentreUpperBaseV1', 'CvSL138CentreJoinV1'):
    shutil.copyfile(ck / f'{m}.lean', src / f'{m}.lean')
    order.append(m)
lst.write_text('\n'.join(order) + '\n')
print(len(order), 'base modules', flush=True)
