#!/usr/bin/env python3
"""Collect the sources still missing for CvSWindowL138ClosedV1.

Usage: resolve_close.py PREBUILT_LIST CODEX_REPO FC_PIN K CK SRC_OUT LIST_OUT

PREBUILT_LIST: file with one directory per line holding flat `.olean`s that
are reused as-is (centre base `restored/` + `base/olean`, centre shards,
centre final). Starting from the target, every import that has no prebuilt
`.olean` gets its source, in this priority:
  1. overrides: the target (CK), `CvSWindowL138OfChecksV1` (K/hb_replay),
     `CvSL138ActualGapV1` (codex_patches, as in `codex_l138/replay-hb.sh`);
  2. `codex_l138/hb/*.lean.src`;
  3. `codex_l138/build_order.tsv` (kind `main`; `PIN:` paths are in CODEX_REPO);
  4. `K/manifests/closure_*.json` (all at pin 0663bb96, no conflicting entries;
     pins in FC_PIN, others in K), sha256-checked.
External roots (Mathlib, Lean, ..., and the Li provider roots) are left to LEAN_PATH. Fails if any
import has neither a prebuilt object nor a source.
"""
import hashlib, json, shutil, sys
from pathlib import Path

plist, codex_repo, fc, k, ck, src_out, lst = map(Path, sys.argv[1:8])
codex = codex_repo / 'research/rh/checkpoints/20261202_window_l138_claude_v1/codex_l138'
EXTERNAL = {'Mathlib', 'Batteries', 'Aesop', 'Qq', 'ProofWidgets', 'Plausible', 'ImportGraph',
            'LeanSearchClient', 'Lean', 'Init', 'Std', 'Lake', 'Cli',
            'Lc', 'Hadamard', 'FunctionsOfOneComplexVariable'}  # last three: Li provider 35df682f

prebuilt = {}
for d in plist.read_text().split():
    for o in Path(d).glob('*.olean'):
        prebuilt.setdefault(o.stem, o)

source, origin, pinned = {}, {}, {}

def add(m, path, tag, sha=None):
    if m not in source:
        source[m], origin[m] = Path(path), tag
        if sha:
            pinned[m] = sha

add('CvSWindowL138ClosedV1', ck / 'CvSWindowL138ClosedV1.lean', 'target')
add('CvSWindowL138OfChecksV1', k / 'hb_replay/CvSWindowL138OfChecksV1.lean', 'hb_replay')
add('CvSL138ActualGapV1', codex / 'codex_patches/CvSL138ActualGapV1.lean.src', 'codex_patches')
for f in sorted((codex / 'hb').glob('*.lean.src')):
    add(f.name[:-len('.lean.src')], f, 'codex/hb')
for line in (codex / 'build_order.tsv').read_text().splitlines()[1:]:
    m, rel, kind = line.split('\t')
    if kind == 'main':
        add(m, codex_repo / rel[4:] if rel.startswith('PIN:') else codex / rel, 'codex/build_order')
for mf in sorted((k / 'manifests').glob('closure_*.json')):
    for r in json.loads(mf.read_text())['build_order']:
        add(r['module'], (fc if r['kind'] == 'pin' else k) / r['path'], mf.stem, r['source_sha256'])

def imports(path):
    out = []
    for l in path.read_text().splitlines():
        if l.startswith('import '):
            out += l.split()[1:]
    return out

need, stack = [], ['CvSWindowL138ClosedV1']
seen = set()
while stack:
    m = stack.pop()
    if m in seen:
        continue
    seen.add(m)
    if m.split('.')[0] in EXTERNAL or (m in prebuilt and m != 'CvSWindowL138ClosedV1'):
        continue
    if m not in source:
        sys.exit(f'NO SOURCE for {m}')
    p = source[m]
    if m in pinned and hashlib.sha256(p.read_bytes()).hexdigest() != pinned[m]:
        sys.exit(f'SHA MISMATCH {m} {p}')
    need.append(m)
    stack += imports(p)

src_out.mkdir(parents=True, exist_ok=True)
for m in need:
    shutil.copyfile(source[m], src_out / f'{m}.lean')
lst.write_text('\n'.join(reversed(need)) + '\n')
used = sorted({m for m in seen if m in prebuilt})
print(f'{len(need)} modules to build, {len(used)} prebuilt imports reused')
for m in sorted(need):
    print(f'  build {m} <- {origin[m]}')
(src_out.parent / 'reused-prebuilt.txt').write_text(
    ''.join(f'{m}\t{prebuilt[m]}\n' for m in used))
