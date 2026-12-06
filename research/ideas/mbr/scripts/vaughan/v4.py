"""Smooth sector weight w(d) (C^inf bump on log-scale, lo..hi). Does the edge term vanish?
Compare max|TypeI_w(n)| with U*X/lo, and energies E_w(TypeI), E_w(TypeII), E_w(mu)."""
import numpy as np, math
from v1 import mobius
from v3 import series

def bump(d, lo, hi):
    t = (np.log(np.maximum(d,1)) - math.log(lo)) / (math.log(hi) - math.log(lo))
    out = np.zeros_like(t)
    m = (t > 0) & (t < 1)
    tt = t[m]
    # smooth step at both ends: exp(-1/(t(1-t))) normalised shape, flat-ish middle
    s = lambda x: np.where(x > 0, np.exp(-1/np.maximum(x,1e-300)), 0.0)
    ramp = lambda x: s(x)/(s(x)+s(1-x))
    out[m] = ramp(np.clip(tt/0.2,0,1)) * ramp(np.clip((1-tt)/0.2,0,1))
    return out

def main():
  for e in (14, 16, 18, 20):
    X = 2**e; lo, hi = int(X**(2/3)), int(X**0.9)
    mu = mobius(hi); d = np.arange(hi+1); L = np.log(np.maximum(d,1)); w = bump(d, lo, hi)
    for U in (4, 16):
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        FF = np.zeros(hi+1)
        for a_ in range(1, U+1):
            if F[a_]:
                b = np.arange(1, U+1); np.add.at(FF, a_*b, F[a_]*F[b])
        FF1 = np.zeros(hi+1)
        for m in np.nonzero(FF)[0]: FF1[m::m] += FF[m]
        t1 = -FF1*L*w; full = mu*L*w; t2 = full - t1
        S1, S2, S = series(X, t1, lo, hi), series(X, t2, lo, hi), series(X, full, lo, hi)
        X2 = X*X
        print(f"X=2^{e} U={U}: max|TypeI_w|/(U X/lo)={np.abs(S1).max()/(U*X/lo):.2f}  "
              f"E/X^2: TypeI_w={S1@S1/X2:.4f} TypeII_w={S2@S2/X2:.3f} mu_w={S@S/X2:.3f}", flush=True)

if __name__ == '__main__':
    main()
