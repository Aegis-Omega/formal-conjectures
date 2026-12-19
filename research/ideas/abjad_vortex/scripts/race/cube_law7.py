"""Mod 7 cube law with zero subtraction: data E(x;7,a) vs model = zeros of all L(chi mod 7) (|t|<60)
+ exact prime-power corrections, with and without the cube (m=3) term."""
import json
import numpy as np
N = 10**10
grid = np.unique(np.logspace(5, 10 - 1e-9, 500).astype(np.int64))
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]
cnt = np.zeros(7, np.int64); rows = []
for lo in range(8, N, SEG):
    hi = min(lo + SEG, N)
    sv = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p); sv[st - lo::p] = False
    ps = np.nonzero(sv)[0] + lo
    for x in grid[(grid >= lo) & (grid < hi)]:
        rows.append((x, *(cnt + np.bincount(ps[ps <= x] % 7, minlength=7))))
    cnt += np.bincount(ps % 7, minlength=7)
R = np.array(rows, float); x = R[:, 0]; C = R[:, 1:]
C[:, [2, 3, 5]] += 1  # primes 2, 3, 5 (< 8) in classes 2, 3, 5
U = range(1, 7)
tot = C[:, 1:].sum(1)
lx = np.log(x); nrm = lx / np.sqrt(x)
E = nrm[:, None] * (6 * C - tot[:, None])
# zeros model
with open("zeros_mod7.json") as fh:
    Z = json.load(fh)
M = np.zeros_like(E)
for k, g in Z.items():
    k = int(k); g = np.array(g)
    chibar = {pow(3, j, 7): np.exp(-2j * np.pi * k * j / 6) for j in range(6)}
    S = (np.exp(1j * np.outer(lx, g)) / (0.5 + 1j * g)).sum(1)
    for a in U: M[:, a] += -np.real(chibar[a] * S)
# exact prime-power corrections  pi = Pi - sum_{m>=2} (1/m) pi_m
P = np.array([p for p in base if p != 7], np.int64)
def corr(mset):
    out = np.zeros_like(E)
    for m in mset:
        r = np.array([pow(int(p), m, 7) for p in P])
        pm = P.astype(float) ** m
        for i, xi in enumerate(x):
            sel = pm <= xi
            c = np.bincount(r[sel], minlength=7).astype(float)
            out[i, 1:] -= (6 * c[1:] - c[1:].sum()) / m
    return out * nrm[:, None]
c_noncube = corr([2] + list(range(4, 34)))
c_cube = corr([3])
tests = [([6], [3, 5]), ([1], [2, 4])]
for cub, non in tests:
    f = lambda A: A[:, cub].mean(1) - A[:, non].mean(1)
    for lo_, hi_ in [(1e5, 1e7), (1e7, 1e10), (1e5, 1e10)]:
        s = (x >= lo_) & (x < hi_)
        r0 = f(E - M - c_noncube)[s]          # residual if there were no cube law
        r1 = f(E - M - c_noncube - c_cube)[s]  # residual with the cube law
        print(f"{cub} vs {non} x∈[{lo_:.0e},{hi_:.0e}): corr(data, zeros model) {np.corrcoef(f(E)[s], f(M)[s])[0,1]:.2f} | "
              f"mean residual without cube term {r0.mean():+.3f}, with cube term {r1.mean():+.3f}, cube term itself {f(c_cube)[s].mean():+.3f}")
