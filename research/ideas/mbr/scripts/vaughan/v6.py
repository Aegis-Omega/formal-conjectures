"""Seed-averaged control for v5: E(TypeII_w)/X^2 with beta = random signs (5 seeds) vs beta = mu."""
import numpy as np
from v1 import mobius
from v3 import series
from v4 import bump
from v5 import conv

def main():
    for e in (14, 16, 18, 20, 22):
        X = 2**e; lo, hi = int(X**(2/3)), int(X**0.9); U = 16
        mu = mobius(hi).astype(float); d = np.arange(hi+1); L = np.log(np.maximum(d, 1)); w = bump(d, lo, hi)
        F = np.zeros(hi+1); F[1:U+1] = mu[1:U+1]
        one = np.ones(hi+1); one[0] = 0
        alpha = -conv(F, one, hi); alpha[1] += 1
        E = lambda b: (lambda S: S@S/X/X)(series(X, conv(alpha, b, hi)*L*w, lo, hi))
        Emu = E(mu - F)
        rs = [E(np.where(d > U, np.abs(mu)*np.random.default_rng(s).choice([-1, 1], hi+1), 0.0)) for s in range(5)]
        print(f"X=2^{e}  mu: {Emu:.2f}   random beta (5 seeds): mean {np.mean(rs):.2f}  min {min(rs):.2f}  max {max(rs):.2f}", flush=True)

if __name__ == '__main__':
    main()
