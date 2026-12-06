# VRDP energy: independent recomputation.
# b(n) = Lambda(n) - 2*[2|n]*Lambda(n/2);  D_j(t) = sum_{n<=2t, n = a_{j+1} mod 9} b(n)
# E(X) = int_X^{2X} sum_j D_j(t)^2 dt  (exact: step function, jumps at t = n/2)
import numpy as np, sys
N = 1 << 22
lam = np.zeros(N + 1)
sieve = np.ones(N + 1, bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
for p in np.nonzero(sieve)[0]:
    q = int(p)
    while q <= N:
        lam[q] = np.log(p); q *= int(p)
b = lam.copy(); b[2::2] -= 2 * lam[1:N//2 + 1]
a = [pow(2, j, 9) for j in range(6)]           # 1,2,4,8,7,5
ind = {a[j]: j for j in range(6)}
res = np.arange(N + 1) % 9
S = np.zeros((6, N + 1))                         # S[j][m] = sum_{n<=m, n = a_{j+1}} b(n)
for j in range(6):
    S[j] = np.cumsum(np.where(res == a[(j + 1) % 6], b, 0.0))
w = np.exp(2j * np.pi / 6)
chi = np.zeros((6, N + 1), complex)
for r, e in ind.items():
    for k in range(6):
        chi[k][res == r] = w ** (k * e)
Bk = np.cumsum(chi * b, axis=1)                  # B_k(m) = sum_{n<=m} chi_k(n) b(n)
def E_blocks(arr, X):                            # int_X^{2X} f(2t) dt with f(m) const on [m, m+1)
    return 0.5 * np.sum(arr[..., 2*X:4*X], axis=-1)
print("X        E/X^2    parseval_err   per-mode E_k/X^2 (k=0..5)")
for e in range(10, 21):
    X = 1 << e
    E = E_blocks(np.sum(S**2, axis=0), X)
    Ek = E_blocks(np.abs(Bk)**2, X) / 6
    print(f"2^{e:<3} {E/X**2:8.4f}  {abs(E-Ek.sum())/E:9.2e}   " + " ".join(f"{v/X**2:7.4f}" for v in Ek))
np.save("Bk_sample.npy", Bk[:, ::1024])
