"""Main term vs energy: M(a) = X * sum_{d,e in I} a_d a_e m(d,e),  m(d,e) = gcd^2/(de) [v2(d)=v2(e)]
(exact mean of r_d r_e over a full period 2 lcm; resonance law). Error = E - M."""
import numpy as np, sys
from v1 import mobius, energy

def jordan2(N):
    J = np.arange(N+1, dtype=np.float64)**2
    is_p = np.ones(N+1, bool); is_p[:2]=False
    for p in range(2, N+1):
        if is_p[p]:
            is_p[2*p::p]=False
            J[p::p] *= (1 - 1/p**2)
    return J

def main_term(X, a, lo, hi, J):
    d = np.arange(hi+1); v2 = np.zeros(hi+1, int)
    t = d.copy()
    for _ in range(25):
        m = (t > 0) & (t % 2 == 0); v2[m] += 1; t[m] //= 2
    tot = 0.0
    w = np.zeros(hi+1); w[lo+1:hi+1] = a[lo+1:hi+1] / d[lo+1:hi+1]
    for j in range(0, int(np.log2(hi))+1):
        wj = np.where(v2 == j, w, 0.0)
        if not wj.any(): continue
        odd = t  # odd part
        # sum over odd k of J2(k) * (sum_{v2(d)=j, k | odd(d)} w_d)^2 ; k | odd(d) <=> k | d for k odd
        s = 0.0
        for k in range(1, hi+1, 2):
            c = wj[k::k].sum()
            if c: s += J[k]*c*c
        tot += 4**j * s
    return X*tot

def run(e):
    X = 2**e; U = int(round(X**(1/3))); lo, hi = int(X**(2/3)), int(X**0.9)
    mu = mobius(hi); J = jordan2(hi)
    F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
    FF = np.zeros(hi+1)
    for a_ in range(1, U+1):
        if F[a_]:
            b = np.arange(1, min(U, hi//a_)+1); np.add.at(FF, a_*b, F[a_]*F[b])
    FF1 = np.zeros(hi+1)
    for m in np.nonzero(FF)[0]: FF1[m::m] += FF[m]
    L = np.log(np.maximum(np.arange(hi+1), 1))
    vecs = {"mu": mu*L, "TypeI": -FF1*L}
    vecs["TypeII"] = vecs["mu"] - vecs["TypeI"]
    out = []
    for k, v in vecs.items():
        E = energy(X, v, lo, hi); M = main_term(X, v, lo, hi, J)
        out.append(f"{k}: E={E/X/X:.3f} M={M/X/X:.3f} (E-M)/X^2={(E-M)/X/X:+.3f}")
    print(f"X=2^{e}  " + " | ".join(out), flush=True)

if __name__ == '__main__':
    for e in map(int, sys.argv[1:]): run(e)
