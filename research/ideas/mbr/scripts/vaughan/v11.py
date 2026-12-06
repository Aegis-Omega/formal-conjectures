"""Paper bound for the recentred Type I part I' = -(F*F*1 - m_U^2):
(1) partial sums Q(x) = sum_{d<=x} (F*F*1(d) - m_U^2) = sum_{a,b<=U} mu(a)mu(b)(floor(x/ab) - x/ab),
    so |Q(x)| <= sum_{a,b<=U} |mu(a)mu(b)| =: Q_U <= U^2.
(2) shell identity + Abel summation: each shell sum |sum q(d) g(d)| <= Q_U (sup g + Var_shell g),
    #shells meeting (lo, hi] <= n/lo + 2, so |T(n)| <= Q_U (n/lo + 2)(sup g) + Q_U Var g,
    E(I') <= X * [Q_U ((2X/lo + 2) G + V)]^2  with G = sup|log w|, V = total variation.
Check: max_x |Q(x)| vs Q_U, and E(I') vs the bound."""
import math
import numpy as np
from v1 import mobius
from v3 import series
from v4 import bump
from v5 import conv

def main():
    for e in (14, 16, 18):
        X = 2**e; U = 16
        mu = mobius(2*X).astype(float)
        QU = sum(abs(mu[a]*mu[b]) for a in range(1, U+1) for b in range(1, U+1))
        for tag, lo, hi in (("middle", int(X**(2/3)), int(X**0.9)), ("top", int(X**0.9), 2*X)):
            d = np.arange(hi+1); g = np.log(np.maximum(d, 1))*bump(d, lo, hi)
            F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
            one = np.ones(hi+1); one[0] = 0
            mU = sum(mu[a]/a for a in range(1, U+1))
            q = conv(conv(F, F, hi), one, hi) - mU*mU; q[0] = 0
            Qmax = np.max(np.abs(np.cumsum(q)))
            T = series(X, -q*g, lo, hi); E = T@T
            G = g.max(); V = np.abs(np.diff(g)).sum()
            bound = X*(QU*((2*X/lo + 2)*G + V))**2
            print(f"X=2^{e} {tag:6s} max|Q|={Qmax:6.2f} Q_U={QU:.0f}  E(I')/X^2={E/X/X:.4f}  bound/X^2={bound/X/X:.3e}  "
                  f"ratio={E/bound:.2e}", flush=True)

if __name__ == '__main__':
    main()
