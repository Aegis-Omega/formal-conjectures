"""Exact Rademacher expectation for Type II with beta_l = eps_l |mu(l)| on l > U:
   E_eps[E(T)] = tr(G) = sum_l sum_{X<=n<2X} A_l(n)^2,   A_l(n) = sum_m alpha_m c(ml) r_{ml}(n),
   c = log * w (smooth sector weight).  A_l is piecewise constant; computed from its breakpoints."""
import numpy as np
from v1 import mobius
from v4 import bump
from v5 import conv

def sq_energy_from_jumps(X, start, pos, jump):
    """sum_{n in [X,2X)} f(n)^2, f(X)=start, f jumps by jump at n = pos (pos in (X,2X))."""
    if pos.size == 0:
        return start*start*X
    o = np.argsort(pos, kind='stable'); pos = pos[o]; jump = jump[o]
    vals = start + np.cumsum(jump)
    edges = np.concatenate(([X], pos, [2*X]))
    lens = np.diff(edges).astype(float)
    v = np.concatenate(([start], vals))
    return float(np.dot(lens, v*v))

def main():
    for e in (14, 16, 18, 20):
        X = 2**e; lo, hi = int(X**(2/3)), int(X**0.9); U = 16
        mu = mobius(hi).astype(float); d = np.arange(hi+1); c = np.log(np.maximum(d, 1))*bump(d, lo, hi)
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        one = np.ones(hi+1); one[0] = 0
        alpha = -conv(F, one, hi); alpha[1] += 1
        msupp = np.nonzero(alpha)[0]
        trG = 0.0
        for l in range(U+1, hi+1):
            if mu[l] == 0: continue
            ms = msupp[(msupp*l > lo) & (msupp*l <= hi)]
            if ms.size == 0: continue
            dd = ms*l; a = alpha[ms]*c[dd]
            keep = a != 0; dd, a = dd[keep], a[keep]
            if dd.size == 0: continue
            q0 = X // dd
            start = float(np.sum(a*np.where(q0 % 2 == 0, 1.0, -1.0)))
            ps, js = [], []
            for di, ai, qi in zip(dd, a, q0):
                k = np.arange(qi+1, (2*X-1)//di + 1)
                if k.size:
                    ps.append(k*di); js.append(2*ai*np.where(k % 2 == 0, 1.0, -1.0))
            pos = np.concatenate(ps) if ps else np.zeros(0, int)
            jmp = np.concatenate(js) if js else np.zeros(0)
            trG += sq_energy_from_jumps(X, start, pos, jmp)
        print(f"X=2^{e} U={U}  exact E_eps[E(TypeII_w)]/X^2 = tr(G)/X^2 = {trG/X/X:.3f}", flush=True)

if __name__ == '__main__':
    main()
