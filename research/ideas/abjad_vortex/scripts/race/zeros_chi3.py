"""Low zeros of L(s, chi) for the cubic character mod 9 with chi(2) = omega (mpmath)."""
import mpmath as mp
mp.mp.dps = 25
w = mp.exp(2j * mp.pi / 3)
chi = [0] * 9
for k in range(6): chi[pow(2, k, 9)] = w ** k
L = lambda s: mp.dirichlet(s, chi)
# Z-like real function: sign changes of Re/Im are unreliable for non-self-dual L; scan |L| minima.
ts = [mp.mpf(i) / 20 for i in range(1, 20 * 30)]
vals = [abs(L(mp.mpf(1) / 2 + 1j * t)) for t in ts]
zs = []
for i in range(1, len(ts) - 1):
    if vals[i] < vals[i - 1] and vals[i] < vals[i + 1] and vals[i] < 0.3:
        z = mp.findroot(L, mp.mpf(1) / 2 + 1j * ts[i])
        if abs(z.real - 0.5) < 1e-10 and all(abs(z - y) > 1e-6 for y in zs): zs.append(z)
for t in [-x / 20 for x in range(1, 20 * 30)][:0]: pass
print("zeros of L(s,chi3) with 0<t<30:", [mp.nstr(z.imag, 10) for z in zs])
# negative t = zeros of conjugate character
vals = [abs(L(mp.mpf(1) / 2 - 1j * t)) for t in ts]
zn = []
for i in range(1, len(ts) - 1):
    if vals[i] < vals[i - 1] and vals[i] < vals[i + 1] and vals[i] < 0.3:
        z = mp.findroot(L, mp.mpf(1) / 2 - 1j * ts[i])
        if abs(z.real - 0.5) < 1e-10 and all(abs(z - y) > 1e-6 for y in zn): zn.append(z)
print("zeros with -30<t<0:", [mp.nstr(z.imag, 10) for z in zn])
