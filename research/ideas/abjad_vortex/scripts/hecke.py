import numpy as np, cmath, math
from collections import Counter, defaultdict
N = 100000
sv = np.ones(N+1, bool); sv[:2] = False
for i in range(2, int(N**.5)+1):
    if sv[i]: sv[i*i::i] = False
primes = [int(p) for p in np.nonzero(sv)[0] if p >= 5]
W = complex(-0.5, math.sqrt(3)/2)            # omega
units = [cmath.exp(1j*math.pi*k/3) for k in range(6)]
def ap(p, D=1):
    x = np.arange(p, dtype=np.int64); v = (x*x % p * x + D) % p
    sq = np.zeros(p, np.int64); sq[(x*x) % p] = 1; leg = 2*sq - 1; leg[0] = 0
    return -int(leg[v].sum())                 # a_p = p + 1 - #E(F_p) (projective)
def primary(p):                               # pi = a + b*omega, N = a^2 - ab + b^2 = p, pi == 2 mod 3
    for b in range(0, int(2*math.sqrt(p/3))+2):
        for s in (1, -1):
            disc = 4*p - 3*b*b
            if disc < 0: continue
            r = math.isqrt(disc)
            if r*r != disc: continue
            for a in ((b + s*r)//2,):
                if a*a - a*b + b*b == p:
                    for (A, B) in [(a,b),(-a,-b),(-b,a-b),(b,b-a),(b-a,-a),(a-b,a)]:   # 6 associates
                        if A % 3 == 2 and B % 3 == 0: return A, B
    return None
# 1) a_p = 0 for p = 2 mod 3 (vortex odd positions)
odd_ok = all(ap(p) == 0 for p in primes if p % 3 == 2 and p < 3000)
print("a_p = 0 for all p = 2 mod 3, p < 3000:", odd_ok)
# 2) for p = 1 mod 3: find u in mu_6 with a_p = Tr(u*pi); study what u depends on
tab, amb, vort = defaultdict(Counter), 0, defaultdict(Counter)
pos9 = {1:0,2:1,4:2,8:3,7:4,5:5}
for p in primes:
    if p % 3 != 1 or p > 20000: continue
    A, B = primary(p); pi = A + B*W; a = ap(p)
    us = [k for k,u in enumerate(units) if abs(2*(u*pi).real - a) < 1e-6]
    if len(us) != 1: amb += 1
    k = us[0]
    tab[(A % 2, B % 2)][k] += 1
    vort[pos9[p % 9]][k] += 1
print("ambiguous u:", amb)
print("u = e^{i pi k/3}: k as a function of primary pi mod 2  (key=(A mod 2, B mod 2)):")
for key in sorted(tab): print("  ", key, dict(tab[key]))
print("k vs vortex position of p mod 9 (even positions only, since p = 1 mod 3):")
for key in sorted(vort): print("  pos", key, dict(vort[key]))
