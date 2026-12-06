"""Independent check of the primitive-frequency transfer (README §3):
  int_X^{2X} |S_res(t)|^2 dt <= (pi/(2 delta))^2 G_X,   delta = 1/(4X),
  S_res(t) = sum_{lambda in residual} c_lambda e(lambda t),  G_X = int |sum_{u<lambda<=u+delta} c_lambda|^2 du.
Also: full energy vs residual (Fourier series of the square waves vs direct sum)."""
import numpy as np
from math import gcd, log, exp

def mobius(N):
    mu = np.ones(N+1, dtype=np.int64); mu[0] = 0
    for p in range(2, N+1):
        if all(p % q for q in range(2, int(p**.5)+1)):
            mu[p::p] *= -1; mu[p*p::p*p] = 0
    return mu

def run(X, D):
    mu = mobius(2*D)
    w = np.zeros(2*D+1)
    for d in range(D+1, 2*D):
        z = d/D; w[d] = mu[d]*log(d)*exp(4-1/((z-1)*(2-z)))
    # direct energy (T piecewise constant on [n, n+1))
    n = np.arange(X, 2*X)
    T = np.zeros(X)
    for d in range(D+1, 2*D):
        if w[d]: T += w[d]*np.where((n//d) % 2 == 0, 1.0, -1.0)
    E_full = T@T
    # residual frequencies
    Q = int(X**(2/3))
    while (Q+1)**3 <= X**2: Q += 1
    while Q**3 > X**2: Q -= 1
    lam, c = [], []
    while Q < 2*D:
        H = max(1, -(-Q**3//X**2))
        for q in range(Q+1, min(2*Q, 2*D)+1):
            B = sum(w[g*q]/g for g in range(1, 2*D//q+1, 2) if D < g*q)
            if B == 0: continue
            for a in range(1, H+1, 2):
                if gcd(a, q) == 1:
                    lam += [a/(2*q), -a/(2*q)]; c += [B/a, -B/a]
        Q *= 2
    lam = np.array(lam); c = np.array(c)
    # residual energy, midpoint rule with step 1/16
    t = X + (np.arange(16*X)+0.5)/16
    S = np.zeros(t.size, complex)
    for i in range(0, lam.size, 512):
        S += np.exp(2j*np.pi*np.outer(t, lam[i:i+512])) @ c[i:i+512]
    E_res = np.sum(np.abs(S)**2)/16 * 4/np.pi**2          # T_res = (2/(pi i)) S
    delta = 1/(4*X)
    ev = sorted([(x-delta, v) for x, v in zip(lam, c)] + [(x, -v) for x, v in zip(lam, c)])
    G = 0.; cur = 0.; prev = None
    for x, v in ev:
        if prev is not None: G += (x-prev)*cur*cur
        cur += v; prev = x
    bound = (np.pi/(2*delta))**2 * G * 4/np.pi**2
    A = np.max(np.abs(w))
    print(f"X={X} D={D} freqs={lam.size}  E_full/X^2={E_full/X**2:.4f}  E_res/X^2={E_res/X**2:.4f}  "
          f"transfer bound/X^2={bound/X**2:.4f}  ok={E_res <= bound}  "
          f"(discarded)/(A^2 X^2 log^2 2X)={abs(E_full-E_res)/(A*A*X*X*log(2*X)**2):.2e}", flush=True)

for k in (10, 12):
    X = 2**k; run(X, int(X**.75))
