"""Test: TypeI(n) = -m_U^2 * Psi(n) + O(U^2 (X/lo) log^2 X)
   m_U = sum_{a<=U} mu(a)/a,  Psi(n) = int_lo^hi log s * (-1)^floor(n/s) ds."""
import numpy as np, sys, math
from v1 import mobius

def series(X, coef, lo, hi):
    diff = np.zeros(X+1); start = 0.0
    for d in range(lo+1, hi+1):
        a = coef[d]
        if a == 0: continue
        q0 = X // d; start += a*(1 if q0 % 2 == 0 else -1)
        k = np.arange(q0+1, (2*X-1)//d + 1)
        if k.size: np.add.at(diff, k*d - X, 2*a*np.where(k % 2 == 0, 1.0, -1.0))
    return start + np.cumsum(diff[:X])

def Psi(n, lo, hi):
    G = lambda s: s*math.log(s) - s
    tot = 0.0
    kmin, kmax = n // hi, n // lo + 1          # blocks s in (n/(k+1), n/k]
    for k in range(max(kmin, 0), kmax + 1):
        a = n/(k+1); b = n/k if k > 0 else float('inf')
        a, b = max(a, lo), min(b, hi)
        if b > a: tot += (1 if k % 2 == 0 else -1)*(G(b) - G(a))
    return tot

def run(e, U):
    X = 2**e; lo, hi = int(X**(2/3)), int(X**0.9)
    mu = mobius(hi)
    F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
    FF = np.zeros(hi+1)
    for a_ in range(1, U+1):
        if F[a_]:
            b = np.arange(1, U+1); np.add.at(FF, a_*b, F[a_]*F[b])
    FF1 = np.zeros(hi+1)
    for m in np.nonzero(FF)[0]: FF1[m::m] += FF[m]
    L = np.log(np.maximum(np.arange(hi+1), 1))
    T1 = series(X, -FF1*L, lo, hi)
    mU = sum(mu[a]/a for a in range(1, U+1))
    ns = np.linspace(X, 2*X-1, 400).astype(int)
    P = np.array([Psi(int(n), lo, hi) for n in ns])
    R = T1[ns - X] + mU**2 * P
    bound = U*U*(X/lo)*math.log(X)**2
    print(f"X=2^{e} U={U} mU={mU:+.4f}  max|TypeI|={np.abs(T1).max():.3e}  max|mU^2 Psi|={np.abs(mU**2*P).max():.3e}  "
          f"max|resid|={np.abs(R).max():.3e}  resid/(U^2 X/lo log^2X)={np.abs(R).max()/bound:.3f}  resid/(U^2 X/lo)={np.abs(R).max()/(U*U*X/lo):.2f}", flush=True)

if __name__ == '__main__':
    for e in (14, 16, 18, 20):
        for U in (4, 8, 16, 32):
            run(e, U)
