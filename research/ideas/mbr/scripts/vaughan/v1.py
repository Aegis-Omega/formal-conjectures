"""MBR / Vaughan probe.
Energy E_I(a) = sum_{X<=n<2X} (sum_{d in I} a_d r_d(n))^2,  r_d(n) = (-1)^floor(n/d).
I = (X^alpha, X^beta]. Vaughan with F = mu*1_{<=U}:
  mu = 2F - F*F*1 + (1 - F*1)*(mu - F)   (exact identity)
For d > U: mu(d) = TypeI(d) + TypeII(d), TypeI = -(F*F*1), TypeII = ((1-F*1)*(mu-F)).
Computed with difference arrays: O(sum_d X/d) per coefficient vector."""
import numpy as np, sys, math

def mobius(N):
    mu = np.ones(N+1, dtype=np.int64); mu[0]=0
    is_p = np.ones(N+1, bool); is_p[:2]=False
    for p in range(2, N+1):
        if is_p[p]:
            is_p[2*p::p]=False
            mu[p::p] *= -1
            mu[p*p::p*p] = 0
    return mu

def energy(X, coef, lo, hi):
    """coef: array indexed by d; uses d in (lo, hi]."""
    diff = np.zeros(X+1)
    start = 0.0
    for d in range(lo+1, hi+1):
        a = coef[d]
        if a == 0: continue
        q0 = X // d
        start += a * (1 if q0 % 2 == 0 else -1)
        k = np.arange(q0+1, (2*X-1)//d + 1)
        if k.size:
            np.add.at(diff, k*d - X, 2*a*np.where(k % 2 == 0, 1.0, -1.0))
    S = start + np.cumsum(diff[:X])
    return float(np.dot(S, S))

def main(e):
    X = 2**e
    U = int(round(X**(1/3)))
    lo, hi = int(X**(2/3)), int(X**0.9)
    D = hi
    mu = mobius(D)
    F = np.zeros(D+1); F[1:U+1] = mu[1:U+1]
    # F*F on m <= min(D, U^2)
    FF = np.zeros(D+1)
    for a in range(1, U+1):
        if F[a]==0: continue
        b = np.arange(1, min(U, D//a)+1)
        np.add.at(FF, a*b, F[a]*F[b])
    FF1 = np.zeros(D+1)          # (F*F*1)(d) = sum_{m|d} FF(m)
    for m in np.nonzero(FF)[0]:
        FF1[m::m] += FF[m]
    d = np.arange(D+1); L = np.log(np.maximum(d,1))
    full = mu*L
    t1 = -FF1*L
    t2 = full - t1
    rng = np.random.default_rng(1)
    rnd = np.abs(mu)*rng.choice([-1,1], D+1)*L
    E = {k: energy(X, v, lo, hi) for k, v in
         [("mu", full), ("TypeI", t1), ("TypeII", t2), ("random", rnd)]}
    X2 = X*X
    nI = int(np.count_nonzero(FF1[lo+1:hi+1]))
    print(f"X=2^{e} U={U} I=({lo},{hi}]  E/X^2: " +
          "  ".join(f"{k}={v/X2:.3f}" for k,v in E.items()) +
          f"   maxTypeI={np.abs(FF1[lo+1:hi+1]).max():.0f} supp(TypeI)={nI}", flush=True)

if __name__ == '__main__':
    for e in map(int, sys.argv[1:]): main(e)
