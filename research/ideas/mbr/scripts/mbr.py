# MBR numerics: resonance law, exact transform, small/large divisor sectors of H, random-sign control.
import numpy as np, math
rng = np.random.default_rng(1)
def v2(n): return (n & -n).bit_length() - 1
# 1. resonance law: sum_{n<2 lcm} r_d r_e == 2 gcd if v2 equal else 0
bad = 0
for d in range(1, 121):
    for e in range(1, 121):
        L = 2 * d * e // math.gcd(d, e)
        n = np.arange(L)
        s = int(np.sum((-1) ** (n // d) * (-1) ** (n // e)))
        want = 2 * math.gcd(d, e) if v2(d) == v2(e) else 0
        bad += (s != want)
print("resonance law: 14400 pairs d,e<=120, mismatches =", bad)
# arithmetic functions
N = 1 << 20
mu = np.ones(N + 1, int); mu[0] = 0
isp = np.ones(N + 1, bool); isp[:2] = False
for p in range(2, N + 1):
    if isp[p]:
        isp[2*p::p] = False
        mu[p::p] *= -1
        mu[p*p::p*p] = 0
lam = np.zeros(N + 1)
for p in np.nonzero(isp)[0]:
    q = int(p)
    while q <= N: lam[q] = math.log(p); q *= int(p)
psi = np.cumsum(lam)
a = mu * np.log(np.maximum(np.arange(N + 1), 1))
# 2. exact transform B(n) = psi(n) - 2 psi(n/2) = - sum_d a_d (floor(n/d) mod 2)
for n in (1000, 77777, 2**19 + 3):
    d = np.arange(1, n + 1)
    lhs = psi[n] - 2 * psi[n // 2]
    rhs = -np.sum(a[1:n+1] * ((n // d) % 2))
    print(f"B({n}): psi-form {lhs:.6f}  mobius-form {rhs:.6f}")
# 3. sectors of H(n) = B(2n) - B(n) over n in [X, 2X)
def sector(coef, R, ns):
    out = np.zeros(len(ns))
    for d in range(1, R + 1):
        if coef[d] == 0: continue
        out += coef[d] * (((ns // d) % 2) - (((2 * ns) // d) % 2))   # -a(q(n)) + a(q(2n)) sign: H = B(2n)-B(n)
    return out
print("\n X      R      E_H/X^2   E_small/X^2  E_small/(X lnX)^2  E_large/X^2  E_rand_small/(X lnX)^2  trivial X R^2 ln^2R / X^2")
for e in range(10, 18):
    X = 1 << e; R = int(X ** (2 / 3)); ns = np.arange(X, 2 * X)
    B = lambda m: psi[m] - 2 * psi[m // 2]
    H = B(2 * ns) - B(ns)
    Hs = sector(a, R, ns)
    rnd = np.abs(a) * rng.choice([-1, 1], size=N + 1) * (mu != 0)
    Hr = sector(rnd, R, ns)
    EH, Es, Er = np.sum(H**2), np.sum(Hs**2), np.sum(Hr**2)
    El = np.sum((H - Hs) ** 2)
    print(f"2^{e:<3} {R:6d} {EH/X**2:9.4f} {Es/X**2:11.4f} {Es/(X*math.log(X))**2:13.4f} {El/X**2:12.4f} {Er/(X*math.log(X))**2:18.4f} {X*R*R*math.log(R)**2/X**2:14.1f}")
