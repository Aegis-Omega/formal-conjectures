"""Exact identity (MbrChebyshev.lean): for n <= N,
  sum_{d<=N} mu(d) log d (-1)^{floor(n/d)} = C_N + 2 psi(n) - 4 psi(floor(n/2)).
So E_full(mu log) over n in [X, 2X), N = 2X, is computed from psi alone, at scales far beyond
direct summation. Delta = psi - x; the linear parts cancel: 2n - 4 floor(n/2) in {0, 2}."""
import numpy as np
from v1 import mobius

def lam(N):
    L = np.zeros(N+1); sieve = np.ones(N+1, bool); sieve[:2] = False
    for p in range(2, int(N**.5)+1):
        if sieve[p]: sieve[p*p::p] = False
    for p in np.nonzero(sieve)[0]:
        pk = p
        while pk <= N: L[pk] = np.log(p); pk *= p
    return L

def main():
    for e in (16, 18, 20, 22, 24):
        X = 2**e; N = 2*X
        mu = mobius(N).astype(float); d = np.arange(N+1)
        C = float(np.sum(mu[1:]*np.log(d[1:])))
        psi = np.cumsum(lam(N))
        n = np.arange(X, 2*X)
        T = C + 2*psi[n] - 4*psi[n//2]
        D = psi[n] - n; D2 = psi[n//2] - n//2
        print(f"X=2^{e}  C_N={C:+10.1f}  E/X^2={T@T/X/X:8.3f}  "
              f"mean (Delta(n)-2Delta(n/2))^2 / X = {np.mean((D-2*D2)**2)/X:7.3f}  "
              f"max|Delta|/sqrt(X)={np.max(np.abs(D))/np.sqrt(X):.3f}", flush=True)

if __name__ == '__main__':
    main()
