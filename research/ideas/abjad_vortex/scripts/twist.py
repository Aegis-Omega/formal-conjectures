import math, cmath
from collections import defaultdict, Counter
exec(open('hecke.py').read().split('# 1)')[0])
pos9 = {1:0,2:1,4:2,8:3,7:4,5:5}
def k_of(p, D, pi):
    a = ap(p, D); us = [k for k,u in enumerate(units) if abs(2*(u*pi).real - a) < 1e-6]
    return us[0] if len(us) == 1 else None
for D in (2, 3, 4, 9, 27, -27, -3, 12, 16):
    by9, byp9, bad = defaultdict(set), defaultdict(Counter), 0
    for p in primes:
        if p % 3 != 1 or p > 8000 or D % p == 0: continue
        A, B = primary(p); pi = A + B*W
        k1, kD = k_of(p, 1, pi), k_of(p, D, pi)
        if k1 is None or kD is None: bad += 1; continue
        r = (kD - k1) % 6
        by9[(A % 9, B % 9)].add(r)          # determined by pi mod 9 ?
        byp9[pos9[p % 9]][r] += 1
    det9 = all(len(v) == 1 for v in by9.values())
    vals = sorted({x for v in by9.values() for x in v})
    detp9 = all(len(c) == 1 for c in byp9.values())
    print(f"D={D:4}: ratio u_D/u_1 values {vals}; determined by pi mod 9: {det9}; determined by p mod 9 (vortex pos): {detp9}; amb={bad}")
    if D in (3, 9, -27, 27):
        for pos in sorted(byp9): print(f"      vortex pos {pos}: {dict(byp9[pos])}")
