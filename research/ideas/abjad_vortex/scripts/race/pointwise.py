"""Pointwise test: E_k(x) = (log x / sqrt x) (pi(x; pair k) - pi(x; all pairs)/3) vs explicit formula from zeros."""
import sys
import numpy as np
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
grid = np.unique(np.logspace(3, np.log10(N) - 1e-9, 400).astype(np.int64))
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]
pair_of = np.full(9, -1)
for k in range(6): pair_of[pow(2, k, 9)] = k % 3
cnt = np.zeros(3, np.int64); out = []
for lo in range(5, N, SEG):
    hi = min(lo + SEG, N)
    s = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p); s[st - lo::p] = False
    ps = np.nonzero(s)[0] + lo
    cp = cnt[None, :] + np.cumsum(np.eye(3, dtype=np.int64)[pair_of[ps % 9]], axis=0)
    gx = grid[(grid >= lo) & (grid < hi)]
    idx = np.searchsorted(ps, gx, side="right") - 1
    for x, i in zip(gx, idx): out.append((x, *(cp[i] if i >= 0 else cnt)))
    cnt = cp[-1]
out = np.array(out, float)
x = out[:, 0]; C = out[:, 1:]
E = (np.log(x) / np.sqrt(x))[:, None] * (C - C.sum(axis=1, keepdims=True) / 3)
g = np.load("zeros_chi3.npy")
S = (np.exp(1j * np.outer(np.log(x), g)) / (0.5 + 1j * g)).sum(axis=1)
M = np.stack([-(2 / 3) * np.real(np.exp(-2j * np.pi * k / 3) * S) for k in range(3)], axis=1)
for lo_ in (1e3, 1e5, 1e7):
    m = x >= lo_
    corr = [np.corrcoef(E[m, k], M[m, k])[0, 1] for k in range(3)]
    agree = (E[m].argmax(1) == M[m].argmax(1)).mean()
    print(f"x>={lo_:.0e}: corr(data,model) per pair {np.round(corr, 3)}, leader agreement {agree:.3f}, mean data E {E[m].mean(0).round(3)}")
np.savetxt(f"pointwise_{N:.0e}.tsv", np.column_stack([x, E, M]), fmt="%.6g", header="x E18 E27 E45 M18 M27 M45")
