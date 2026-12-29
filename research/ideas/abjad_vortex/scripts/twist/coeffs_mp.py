# Same a_n as coeffs.py but exact: integer a_p(E) times chi values in mpmath precision.
import mpmath as mp
from coeffs import ap_E, DLOG
def coeffs_mp(k, nmax):
    chi = lambda n: mp.mpc(0) if n % 3 == 0 else mp.expjpi(mp.mpf(2*DLOG[n % 9]*k)/6)
    primes = [p for p in range(2, nmax+1) if all(p % q for q in range(2, int(p**.5)+1))]
    pp = {}
    for p in primes:
        if p in (2, 3): pp[p] = [mp.mpc(1)] + [mp.mpc(0)]*20; continue
        c = chi(p); a = ap_E(p)*c; seq = [mp.mpc(1), a]; q = p
        while q*p <= nmax: seq.append(a*seq[-1] - c*c*p*seq[-2]); q *= p
        pp[p] = seq
    out = [mp.mpc(0), mp.mpc(1)]
    for n in range(2, nmax+1):
        m, v = n, mp.mpc(1)
        for p in primes:
            if p*p > m: break
            e = 0
            while m % p == 0: m //= p; e += 1
            if e: v *= pp[p][e]
        if m > 1: v *= pp[m][1]
        out.append(v)
    return out
