# For which modulus M is "q is a cube mod p" a function of the pair (p mod M, a_p mod M)?
# p = 1 mod 3 split primes of y^2 = x^3+1; a_p = 2a, p = a^2 + 3 b^2, a = 1 mod 3.
# (2 at M=9 is the vortex law of VortexTraceV1.)
import numpy as np, math
from collections import defaultdict
X = 3*10**6
sv = np.ones(X+1, bool); sv[:2] = False
for i in range(2, int(X**.5)+1):
    if sv[i]: sv[i*i::i] = False
rows = []
for b in range(0, int(math.isqrt(X//3))+2):
    for a in range(-math.isqrt(X)-1, math.isqrt(X)+2):
        if a % 3 != 1: continue
        p = a*a + 3*b*b
        if p <= X and p % 3 == 1 and sv[p] and p > 7: rows.append((p, a, b))
print("split primes:", len(rows))
def determined(q, M):
    seen = defaultdict(set)
    for p, a, b in rows:
        if p == q: continue
        seen[(p % M, (2*a) % M)].add(pow(q, (p-1)//3, p) == 1)
    amb = sum(1 for v in seen.values() if len(v) > 1)
    return amb, len(seen)
for q in (2, 3, 5, 7, 11, 13):
    out = []
    for M in (9, 18, 27, 36, 45, 63, 81, 4*q*9, 9*q, 9*q*q, 27*q):
        amb, cells = determined(q, M)
        out.append(f"M={M}:{'YES' if amb == 0 else f'no({amb}/{cells})'}")
    print(f"q={q:2d}  " + "  ".join(out))
