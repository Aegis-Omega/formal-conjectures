# a_n of E: y^2 = x^3 + 1 twisted by Dirichlet chi_k mod 9 (chi_k(2^j) = e^{2 pi i j k/6}); k=0 -> E itself
import numpy as np, cmath, math
def ap_E(p):
    x = np.arange(p, dtype=np.int64); v = (x*x % p * x + 1) % p
    sq = np.zeros(p, np.int64); sq[(x*x) % p] = 1; leg = 2*sq - 1; leg[0] = 0
    return -int(leg[v].sum())
DLOG = {1:0,2:1,4:2,8:3,7:4,5:5}
def chi(k, n):
    if n % 3 == 0: return 0j if k else 1+0j
    return cmath.exp(2j*math.pi*DLOG[n % 9]*k/6)
def coeffs(k, nmax, a3=0j):
    a = [0j]*(nmax+1); a[1] = 1+0j
    sieve = list(range(nmax+1)); primes = [p for p in range(2, nmax+1) if all(p % q for q in range(2, int(p**.5)+1))]
    pp = {}
    for p in primes:
        if p == 2: seq = [1, 0]                              # additive at 2
        elif p == 3: seq = [1, a3]                           # trivial unless a3 given
        else:
            c = chi(k, p); ap = ap_E(p)*c; seq = [1, ap]; q = p
            while q*p <= nmax: seq.append(ap*seq[-1] - c*c*p*seq[-2]); q *= p
        if p in (2, 3):
            q = p
            while q*p <= nmax: seq.append(seq[-1]*a3 if p == 3 else 0); q *= p
        pp[p] = seq
    for n in range(2, nmax+1):
        m, val = n, 1+0j
        for p in primes:
            if p*p > m: break
            e = 0
            while m % p == 0: m //= p; e += 1
            if e: val *= pp[p][e]
        if m > 1: val *= pp[m][1]
        a[n] = val
    return a
