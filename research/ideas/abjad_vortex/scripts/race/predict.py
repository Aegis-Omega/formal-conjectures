"""Explicit-formula prediction of the mirror-pair race mod 9 from zeros of L(s, chi3).
E_k(x) ~ -(2/3) Re( w^{-k} sum_gamma x^{i gamma} / (1/2 + i gamma) ),  pair k = {2^k, 2^{k+3}} mod 9."""
import sys
import numpy as np
import mpmath as mp
mp.mp.dps = 20
T = float(sys.argv[1]) if len(sys.argv) > 1 else 60
w = mp.exp(2j * mp.pi / 3)
chi = [0] * 9
for k in range(6): chi[pow(2, k, 9)] = w ** k
L = lambda s: mp.dirichlet(s, chi)
zs = []
for sgn in (1, -1):
    t = 0.05; prev2 = prev1 = None
    while t < T:
        v = abs(L(0.5 + 1j * sgn * t))
        if prev2 is not None and prev1 < prev2 and prev1 < v and prev1 < 0.3:
            z = mp.findroot(L, 0.5 + 1j * sgn * (t - 0.05))
            if abs(z.real - 0.5) < 1e-8 and all(abs(complex(z) - y) > 1e-6 for y in zs): zs.append(complex(z))
        prev2, prev1 = prev1, v; t += 0.05
g = np.array(sorted(z.imag for z in zs))
print(f"{len(g)} zeros |t|<{T}; lowest |t|: {g[np.argmin(abs(g))]:.6f}")
np.save("zeros_chi3.npy", g)
names = ["{1,8}", "{2,7}", "{4,5}"]
for lo, hi in [(np.log(5), np.log(1e8)), (np.log(5), np.log(1e10)), (0, 1e6)]:
    u = np.random.default_rng(0).uniform(lo, hi, 400000)
    S = (np.exp(1j * np.outer(u, g)) / (0.5 + 1j * g)).sum(axis=1)
    E = np.stack([-(2 / 3) * np.real(np.exp(-2j * np.pi * k / 3) * S) for k in range(3)], axis=1)
    lead = np.bincount(E.argmax(axis=1), minlength=3) / len(u)
    print(f"log x in [{lo:.1f},{hi:.3g}]: predicted lead density", dict(zip(names, lead.round(4))))
