"""Growth of G_X (README §3 residual target) for w = mu*log*bump vs Rademacher signs on the
same squarefree support. Vectorised O(M log M) endpoint sweep. Coefficient factor 2/(pi i)
omitted (same convention as verify_spectral.py). Target: G_X << X^eps."""
import numpy as np, sys
from math import log

def mobius(N):
    mu = np.ones(N+1, dtype=np.int64); mu[0] = 0
    sieve = np.ones(N+1, bool); sieve[:2] = False
    for p in range(2, int(N**.5)+1):
        if sieve[p]: sieve[p*p::p] = False
    for p in np.nonzero(sieve)[0]:
        mu[p::p] *= -1; mu[p*p::p*p] = 0
    return mu

def gx(X, D, kind, seed=1601):
    mu = mobius(2*D); rng = np.random.default_rng(seed)
    d = np.arange(2*D+1); z = d/D
    bump = np.zeros(2*D+1); m = (z > 1) & (z < 2)
    bump[m] = np.exp(4 - 1/((z[m]-1)*(2-z[m])))
    s = mu.astype(float) if kind == 'mu' else np.abs(mu)*rng.choice([-1.0, 1.0], 2*D+1)
    w = s*np.log(np.maximum(d, 1))*bump
    Q = int(X**(2/3))
    while (Q+1)**3 <= X**2: Q += 1
    while Q**3 > X**2: Q -= 1
    lam, c = [], []
    while Q < 2*D:
        H = max(1, -(-Q**3//X**2))
        a = np.arange(1, H+1, 2)
        for q in range(Q+1, min(2*Q, 2*D)+1):
            g = np.arange(1, 2*D//q+1, 2); g = g[g*q > D]
            B = np.sum(w[g*q]/g)
            if B == 0: continue
            aa = a[np.gcd(a, q) == 1]
            lam.append(aa/(2*q)); c.append(B/aa)
        Q *= 2
    lam = np.concatenate(lam); c = np.concatenate(c)
    lam = np.concatenate([lam, -lam]); c = np.concatenate([c, -c])
    delta = 1/(4*X)
    x = np.concatenate([lam-delta, lam]); v = np.concatenate([c, -c])
    o = np.argsort(x, kind='stable'); x = x[o]; v = v[o]
    run = np.cumsum(v)
    G = np.sum(np.diff(x)*run[:-1]**2)
    return lam.size, G

for e in range(12, int(sys.argv[1])+1, 2):
    X = 2**e
    for tag, D in (("D=X^.75", int(X**.75)), ("D=X^.9", int(X**.9))):
        M, Gm = gx(X, D, 'mu'); _, Gr = gx(X, D, 'random')
        print(f"X=2^{e} {tag:8s} M={M:9d}  G_mu={Gm:.4f}  G_rand={Gr:.4f}  "
              f"G_mu/log^2X={Gm/log(X)**2:.5f}", flush=True)
