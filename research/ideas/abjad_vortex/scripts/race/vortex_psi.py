"""Vortex hypothesis V(theta) numerically: errors psi(x; a) - x/6 for the six vortex classes mod 9 (Chebyshev psi, all prime powers)."""
import sys
import numpy as np
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
grid = np.unique(np.logspace(3, np.log10(N) - 1e-9, 500).astype(np.int64))
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]
V = [1, 2, 4, 8, 7, 5]
# prime powers p^m, m >= 2 (p <= sqrt N): list of (value, log p)
pp = []
for p in base:
    q = int(p) * int(p)
    while q <= N: pp.append((q, np.log(p))); q *= int(p)
pp.sort(); ppv = np.array([v for v, _ in pp]); ppl = np.array([l for _, l in pp]); ppr = ppv % 9
psi = np.zeros(9); rows = []; pidx = 0
for lo in range(2, N, SEG):
    hi = min(lo + SEG, N)
    sv = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p); sv[st - lo::p] = False
    ps = np.nonzero(sv)[0] + lo
    lg = np.log(ps.astype(float)); r = ps % 9
    for x in grid[(grid >= lo) & (grid < hi)]:
        m = ps <= x
        cur = psi + np.bincount(r[m], weights=lg[m], minlength=9)
        k = np.searchsorted(ppv, x, side="right")
        cur += np.bincount(ppr[:k], weights=ppl[:k], minlength=9)
        rows.append((x, *(cur[a] - x / 6 for a in V)))
    psi += np.bincount(r, weights=lg, minlength=9)
R = np.array(rows); x = R[:, 0]; E = R[:, 1:]
mx = np.abs(E).max(axis=1)
print(f"N={N:.0e}: max_a |psi(x;a) - x/6| / sqrt(x) over x in [1e3,N]: max {np.max(mx/np.sqrt(x)):.3f}, at x≈{x[np.argmax(mx/np.sqrt(x))]:.3g}")
for X in (1e5, 1e6, 1e7, 1e8, 1e9, 1e10):
    sel = x <= X
    if sel.sum() == 0 or X > N: continue
    M = mx[sel].max()
    print(f"  X={X:.0e}: max err {M:10.1f}   effective theta = log(max err)/log X = {np.log(M)/np.log(X):.4f}   max err/(sqrt X log^2 X) = {M/np.sqrt(X)/np.log(X)**2:.4f}")
