# Which vortex level M makes "E(F_p) has full m-torsion" a function of (p mod M, a_p mod M)?
with open('levels.py') as fh: exec(fh.read().split('def determined')[0])
from collections import defaultdict
full = lambda a, b, m: (2*b) % m == 0 and (a + b - 1) % m == 0
Ms = (9, 12, 18, 24, 36, 48, 72, 81, 108, 144, 216, 324, 648, 1296)
for m in (2, 3, 4, 6, 8, 9, 12, 18, 36):
    ok = []
    for M in Ms:
        seen = defaultdict(set)
        for p, a, b in rows: seen[(p % M, (2*a) % M)].add(full(a, b, m))
        if all(len(v) == 1 for v in seen.values()): ok.append(M)
    frac = sum(full(a, b, m) for p, a, b in rows) / len(rows)
    print(f"m={m:2d}: share with full m-torsion {frac:.4f};  readable at M in {ok[:4] if ok else 'none tested'}")
