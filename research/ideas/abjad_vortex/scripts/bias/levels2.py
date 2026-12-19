# For q >= 5: is "q cube mod p" a function of (a mod M, b mod M) (i.e. of the Hecke generator a + b sqrt-3)?
with open('levels.py') as fh: exec(fh.read().split('def determined')[0])
from collections import defaultdict
def det_ab(q, M):
    seen = defaultdict(set)
    for p, a, b in rows:
        if p == q: continue
        seen[(a % M, b % M)].add(pow(q, (p-1)//3, p) == 1)
    return sum(1 for v in seen.values() if len(v) > 1), len(seen)
for q in (2, 3, 5, 7, 11, 13):
    print(f"q={q:2d} " + "  ".join(f"M={M}:{'YES' if det_ab(q,M)[0]==0 else 'no'}" for M in sorted({3, 9, q, 3*q, 9*q, 27, 81})))
