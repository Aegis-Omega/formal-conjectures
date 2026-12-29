"""Type II: does the arithmetic of beta = mu on (U, inf) matter?
TypeII_w(d) = ((1 - F*1) * (mu - F))(d), smooth sector weight w.  Replace beta = mu-F by
(a) random signs on squarefree l > U (same support), keep alpha = 1 - F*1.
(b) Liouville-free control: beta = mu but alpha random.
Compare E/X^2 growth."""
import numpy as np
from v1 import mobius
from v3 import series
from v4 import bump

def conv(a, b, N):
    out = np.zeros(N+1)
    for m in np.nonzero(a[:N+1])[0]:
        k = N // m
        if k: out[m*np.arange(1, k+1)] += a[m]*b[1:k+1]
    return out

def main():
    rng = np.random.default_rng(7)
    for e in (14, 16, 18, 20):
        X = 2**e; lo, hi = int(X**(2/3)), int(X**0.9); U = 16
        mu = mobius(hi).astype(float); d = np.arange(hi+1); L = np.log(np.maximum(d, 1)); w = bump(d, lo, hi)
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        one = np.ones(hi+1); one[0] = 0
        F1 = conv(F, one, hi)
        alpha = -F1; alpha[1] += 1            # delta - F*1
        beta = mu - F
        rb = np.where(np.arange(hi+1) > U, np.abs(mu)*rng.choice([-1, 1], hi+1), 0.0)
        ra = np.where(np.arange(hi+1) > U, rng.choice([-1, 1], hi+1)*np.abs(alpha), 0.0)
        X2 = X*X
        res = []
        for name, a_, b_ in (("mu", alpha, beta), ("beta=random", alpha, rb), ("alpha=random", ra, beta)):
            c = conv(a_, b_, hi)
            S = series(X, c*L*w, lo, hi)
            res.append(f"{name}: {S@S/X2:.3f}")
        print(f"X=2^{e} U={U}  E(TypeII_w)/X^2  " + "  ".join(res), flush=True)

if __name__ == '__main__':
    main()
