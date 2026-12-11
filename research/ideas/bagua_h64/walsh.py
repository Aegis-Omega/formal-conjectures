"""Walsh spectrum of primes on hexagrams (low 6 bits of p).
W_s(x) = sum_{3 <= p <= x} (-1)^{popcount(p & s)};  normalized E_s(x) = W_s(x) log x / sqrt x.
Prediction (Rubinstein-Sarnak + odd squares = 1 mod 8): mean E_s = -1 for s in {2,4,6}, +1 for s in {3,5,7}, 0 otherwise (s >= 2)."""
import sys
import numpy as np
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
grid = np.unique(np.logspace(4, np.log10(N) - 1e-9, 600).astype(np.int64))
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]
H = np.array([[(-1) ** bin(a & s).count("1") for a in range(64)] for s in range(64)])
cnt = np.zeros(64, np.int64); rows = []
for lo in range(3, N, SEG):
    hi = min(lo + SEG, N)
    sv = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p); sv[st - lo::p] = False
    ps = np.nonzero(sv)[0] + lo
    gx = grid[(grid >= lo) & (grid < hi)]
    if gx.size:
        r = ps % 64
        for x in gx:
            c = cnt + np.bincount(r[ps <= x], minlength=64)
            rows.append((x, *(H @ c)))
    cnt += np.bincount(ps % 64, minlength=64)
R = np.array(rows, float); x = R[:, 0]; W = R[:, 1:]
E = W * (np.log(x) / np.sqrt(x))[:, None]
np.savetxt(f"walsh_{N:.0e}.tsv", np.column_stack([x, E]), fmt="%.5g")
pred = np.zeros(64); pred[[2, 4, 6]] = -1; pred[[3, 5, 7]] = 1
for lo in (1e4, 1e6, 1e8):
    m = x >= lo
    mu = E[m].mean(0); sd = E[m].std(0)
    print(f"\nx >= {lo:.0e} ({m.sum()} grid pts, log-uniform):")
    print("  lower trigram masks 2..7  mean E:", {s: round(mu[s], 3) for s in range(2, 8)}, " predicted:", {s: int(pred[s]) for s in range(2, 8)})
    up = [s for s in range(8, 64)]
    print(f"  upper/mixed masks 8..63: mean of means {mu[up].mean():+.3f}, max |mean| {abs(mu[up]).max():.3f}, typical sd {np.median(sd[up]):.3f}")
    lo3 = mu[2:8] * pred[2:8]
    print(f"  sign agreement lower trigram: {(lo3 > 0).sum()}/6; masks 8..63 with |mean|>0.5: {[s for s in up if abs(mu[s]) > 0.5]}")
print("\nW_0 =", int(W[-1, 0]), " W_1 =", int(W[-1, 1]), "(every prime >2 has yang bottom line: W_1 = -W_0)")
