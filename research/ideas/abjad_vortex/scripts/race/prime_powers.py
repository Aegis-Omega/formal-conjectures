"""Add exact prime-power corrections pi = Pi - (1/2) pi_sq - (1/3) pi_cube - ... to the zero model (pointwise_1e+09.tsv)."""
import numpy as np
d = np.loadtxt("pointwise_1e+09.tsv"); x = d[:, 0]; E = d[:, 1:4]; M = d[:, 4:7]
print("check: p^3 mod 9 for p != 3:", sorted({pow(p, 3, 9) for p in range(2, 200) if all(p % q for q in range(2, p)) and p != 3}))
P = np.array([p for p in range(2, 40000) if all(p % q for q in range(2, int(p**0.5) + 1))]); P = P[P != 3]
pair_of = np.full(9, -1)
for k in range(6): pair_of[pow(2, k, 9)] = k % 3
C = np.zeros_like(M)
for m in range(2, 31):  # p^m <= 1e9
    pk = pair_of[np.array([pow(int(p), m, 9) for p in P])]
    for i, xi in enumerate(x):
        sel = P.astype(float) ** m <= xi
        cnt = np.bincount(pk[sel], minlength=3).astype(float)
        C[i] -= (cnt - cnt.sum() / 3) / m
C *= (np.log(x) / np.sqrt(x))[:, None]
M2 = M + C
for lo in (1e3, 1e5, 1e7):
    s = x >= lo
    print(f"x>={lo:.0e}: data mean {E[s].mean(0).round(3)}  zeros-only {M[s].mean(0).round(3)}  zeros+powers {M2[s].mean(0).round(3)}"
          f"  corr {[round(np.corrcoef(E[s, k], M2[s, k])[0, 1], 3) for k in range(3)]}  leader agree {(E[s].argmax(1) == M2[s].argmax(1)).mean():.3f}"
          f"  resid std {(E[s] - M2[s]).std(0).round(3)}")
np.savetxt("pointwise_1e+09_powers.tsv", np.column_stack([x, E, M2]), fmt="%.6g", header="x E18 E27 E45 M18 M27 M45 (zeros+prime powers)")
