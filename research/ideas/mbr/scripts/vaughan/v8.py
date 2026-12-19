"""Shell identity: T(n) = sum_d a_d r_d(n) = sum_k (-1)^k s_k(n),  s_k(n) = sum_{n/(k+1) < d <= n/k} a_d.
A coherent rectangle is a subset of one shell. For the real Type II coefficients
a_d = (alpha*beta)(d) c(d) (beta = mu on l > U), measure on shells k ~ X^kappa:
  theta = rms_n |s_k(n)| / mean_n sum_{shell}|a_d|        (0 = full cancellation, 1 = coherent)
  ratio to random-sign size sqrt(sum_{shell} a_d^2).
Heuristic: E <= X^{2+eps} on shells k ~ X^kappa needs theta <= X^{-(1-3 kappa)/2}  (= RH square-root size)."""
import numpy as np
from v1 import mobius
from v5 import conv

def main():
    for e in (18, 20, 22):
        X = 2**e; U = 16; hi = 2*X
        mu = mobius(hi).astype(float); d = np.arange(hi+1); c = np.log(np.maximum(d, 1))
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        one = np.ones(hi+1); one[0] = 0
        alpha = -conv(F, one, hi); alpha[1] += 1
        beta = mu - F
        a = conv(alpha, beta, hi)*c                 # Type II coefficients (all d)
        Ca, Cabs, Csq = np.cumsum(a), np.cumsum(np.abs(a)), np.cumsum(a*a)
        ns = np.linspace(X, 2*X-1, 2000).astype(int)
        for kappa in (0.05, 0.1, 0.125, 0.2, 0.25, 0.3):
            k = max(1, int(X**kappa))
            top, bot = ns//k, ns//(k+1)
            s = Ca[top] - Ca[bot]; ab = Cabs[top] - Cabs[bot]; rs = np.sqrt(Csq[top] - Csq[bot])
            theta = np.sqrt(np.mean(s*s))/np.mean(ab)
            need = X**(-(1-3*kappa)/2)
            print(f"X=2^{e} kappa={kappa:.3f} k={k:5d} shell len~{X/k/k:9.0f}  theta={theta:.4f}  "
                  f"rms|s|/random={np.sqrt(np.mean(s*s))/np.mean(rs):.3f}  needed theta<=X^-(1-3k)/2={need:.4f}", flush=True)

if __name__ == '__main__':
    main()
