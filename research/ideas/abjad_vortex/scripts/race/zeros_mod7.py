"""Zeros (|t|<T) of all non-principal L(s, chi) mod 7; chi_k(3^j) = exp(2 pi i k j / 6), 3 is a primitive root mod 7."""
import sys, json
import mpmath as mp
mp.mp.dps = 20
T = float(sys.argv[1]) if len(sys.argv) > 1 else 60
out = {}
for k in range(1, 6):
    chi = [0] * 7
    for j in range(6): chi[pow(3, j, 7)] = mp.exp(2j * mp.pi * k * j / 6)
    L = lambda s: mp.dirichlet(s, chi)
    zs = []
    for sgn in (1, -1):
        t = 0.04; p2 = p1 = None
        while t < T:
            v = abs(L(0.5 + 1j * sgn * t))
            if p2 is not None and p1 < p2 and p1 < v and p1 < 0.35:
                try:
                    z = mp.findroot(L, 0.5 + 1j * sgn * (t - 0.04))
                    if abs(z.real - 0.5) < 1e-8 and all(abs(complex(z).imag - y) > 1e-6 for y in zs): zs.append(complex(z).imag)
                except Exception:  # findroot did not converge from this start: skip the candidate
                    pass  # (not `continue`: the step t += 0.04 below must still run)
            p2, p1 = p1, v; t += 0.04
    out[k] = sorted(zs)
    print(k, len(zs), "lowest", min(zs, key=abs), flush=True)
with open("zeros_mod7.json", "w") as fh:
    json.dump(out, fh)
