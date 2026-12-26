"""Prime race between Rodin's vortex triads and mirror pairs mod 9 (log density, segmented sieve)."""
import sys
import numpy as np

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**9
SEG = 10**7
small = np.ones(int(N**0.5) + 2, bool); small[:2] = False
for i in range(2, int(len(small)**0.5) + 1):
    if small[i]: small[i*i::i] = False
base = np.nonzero(small)[0]

PAIR = {1: 0, 8: 0, 2: 1, 7: 1, 4: 2, 5: 2}
TRI = {1: 0, 4: 0, 7: 0, 2: 1, 5: 1, 8: 1}
pair_of = np.full(9, -1); tri_of = np.full(9, -1)
for a, k in PAIR.items(): pair_of[a] = k
for a, k in TRI.items(): tri_of[a] = k

cnt_pair = np.zeros(3, np.int64); cnt_tri = np.zeros(2, np.int64)
lead_pair = np.zeros(3); tie_pair = 0.0; tri_ahead = 0.0; tri_tie = 0.0
order = {}; last_p = 5.0; total = 0.0
for lo in range(5, N, SEG):
    hi = min(lo + SEG, N)
    s = np.ones(hi - lo, bool)
    for p in base:
        if p * p >= hi: break
        st = max(p * p, (lo + p - 1) // p * p)
        s[st - lo::p] = False
    ps = np.nonzero(s)[0] + lo
    if ps.size == 0: continue
    r = ps % 9
    pk = pair_of[r]; tk = tri_of[r]
    cp = cnt_pair[None, :] + np.cumsum(np.eye(3, dtype=np.int64)[pk], axis=0)
    ct = cnt_tri[None, :] + np.cumsum(np.eye(2, dtype=np.int64)[tk], axis=0)
    nxt = np.append(ps[1:], hi).astype(float)
    w = np.log(nxt / ps)  # log-measure of [p_i, p_{i+1})
    mx = cp.max(axis=1); ismax = cp == mx[:, None]; uniq = ismax.sum(axis=1) == 1
    for k in range(3): lead_pair[k] += w[uniq & ismax[:, k]].sum()
    tie_pair += w[~uniq].sum()
    d = ct[:, 1] - ct[:, 0]
    tri_ahead += w[d > 0].sum(); tri_tie += w[d == 0].sum()
    key = np.argsort(-cp, axis=1, kind="stable")[:, 0] * 9 + np.argsort(-cp, axis=1, kind="stable")[:, 1] * 3 + np.argsort(-cp, axis=1, kind="stable")[:, 2]
    for kv in np.unique(key[uniq]): order[int(kv)] = order.get(int(kv), 0.0) + w[uniq & (key == kv)].sum()
    total += w.sum(); cnt_pair = cp[-1]; cnt_tri = ct[-1]

names = ["{1,8}", "{2,7}", "{4,5}"]
print(f"N={N:.0e}  counts pairs {dict(zip(names, cnt_pair.tolist()))}  triads {{1,4,7}}={cnt_tri[0]} {{2,5,8}}={cnt_tri[1]}")
print("triad race: log-density {2,5,8} ahead = %.5f, tie = %.5f" % (tri_ahead / total, tri_tie / total))
print("pair race: log-density each pair strictly leads:", {n: round(v / total, 5) for n, v in zip(names, lead_pair)}, "ties", round(tie_pair / total, 5))
print("pair orderings (leader>second>third):")
for kv, v in sorted(order.items(), key=lambda t: -t[1]):
    a, b, c = kv // 9, kv // 3 % 3, kv % 3
    print(f"  {names[a]}>{names[b]}>{names[c]}: {v / total:.5f}")
