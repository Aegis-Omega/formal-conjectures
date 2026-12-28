# Usage: python3 -I same-check.py <replay dir> <AuditSeven.tsv from the import-Mathlib build of AegisEtaSevenV1>
# For every audit root whose constant count differs from the record, test whether the recorded
# sortedNamesSha256 equals the hash of our sorted constants plus Real.instStarOrderedRing.
import sys, json, hashlib
from collections import deque
X = 'Real.instStarOrderedRing'
def load(p):
    g = {}
    for line in open(p):
        name, owner, kind, *deps = line.rstrip('\n').split('\t')
        g[name] = (owner, deps)
    return g
def closure(g, r):
    seen = {r}; q = deque([r])
    while q:
        for d in g[q.popleft()][1]:
            if d not in seen: seen.add(d); q.append(d)
    return seen
R, full = sys.argv[1], load(sys.argv[2])
direct = sorted(n for n, (o, ds) in full.items() if X in ds)
print('with import Mathlib, constants that use', X, 'directly:', direct)
for a in ('AuditEta', 'AuditMasks', 'AuditArtin', 'AuditOverlay'):
    g = load(f'{R}/{a}.tsv'); b = json.load(open(f'{R}/evidence/{a}.json')); o = json.load(open(f'{R}/{a}.json'))
    same = sum(all(b[k][j] == o[k][j] for j in ('constants', 'axioms', 'sortedNamesSha256', 'sensitive', 'rootOwner')) for k in b)
    print(a, 'roots', len(b), 'identical records', same)
    for k in b:
        if b[k]['constants'] == o[k]['constants']: continue
        c = closure(g, k)
        h = hashlib.sha256(('\n'.join(sorted(c | {X})) + '\n').encode()).hexdigest()
        print(' ', k, 'ours', len(c), 'recorded', b[k]['constants'], 'uses', [n for n in direct if n in c],
              'X in ours', X in c, 'recorded hash = ours + X:', h == b[k]['sortedNamesSha256'])
