"""Cube law test: normalized E(x;q,a) = (log x/sqrt x)(phi(q) pi(x;q,a) - pi(x)), predicted cube offset -(N3(a)-1) x^{-1/6}.
Compare classes with equal square-root count N2 so the Rubinstein-Sarnak term cancels."""
import sys
import numpy as np
N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
QS = [7, 11, 13]
grid = np.unique(np.logspace(5, np.log10(N) - 1e-9, 500).astype(np.int64))
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]
cnt = {q: np.zeros(q, np.int64) for q in QS}; rows = []
for lo in range(14, N, SEG):  # start after 13 so every q-class count starts from primes > q
    hi = min(lo + SEG, N)
    sv = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p); sv[st - lo::p] = False
    ps = np.nonzero(sv)[0] + lo
    for x in grid[(grid >= lo) & (grid < hi)]:
        m = ps[ps <= x]
        rows.append((x, *np.concatenate([cnt[q] + np.bincount(m % q, minlength=q) for q in QS])))
    for q in QS: cnt[q] += np.bincount(ps % q, minlength=q)
R = np.array(rows, float); x = R[:, 0]; off = 1
for q in QS:
    C = R[:, off:off + q]; off += q
    units = list(range(1, q)); tot = C[:, units].sum(1)
    E = (np.log(x) / np.sqrt(x))[:, None] * ((q - 1) * C - tot[:, None])
    N2 = {a: sum(1 for c in units if c * c % q == a) for a in units}
    N3 = {a: sum(1 for c in units if c ** 3 % q == a) for a in units}
    print(f"\nq={q}: cubes {sorted(a for a in units if N3[a])}, squares {sorted(a for a in units if N2[a])}")
    for n2 in sorted(set(N2.values())):
        cls = [a for a in units if N2[a] == n2]
        cub = [a for a in cls if N3[a] > 0]; non = [a for a in cls if N3[a] == 0]
        if not cub or not non: continue
        d = E[:, cub].mean(1) - E[:, non].mean(1)
        pred = -(np.mean([N3[a] for a in cub]) - np.mean([N3[a] for a in non])) * x ** (-1 / 6)
        for lo_, hi_ in [(1e5, 1e7), (1e7, 1e10)]:
            s = (x >= lo_) & (x < hi_)
            print(f"  N2={n2}: cube classes {cub} minus non-cube {non}, x in [{lo_:.0e},{hi_:.0e}): "
                  f"mean data {d[s].mean():+.3f} (sem≈{d[s].std()/np.sqrt(s.sum()/25):.3f}), predicted {pred[s].mean():+.3f}")
