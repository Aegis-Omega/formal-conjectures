# VRDP task 3: prime-power orders, diagonal/off-diagonal split, zeta-mode zero prediction.
import numpy as np, mpmath as mp
N = 1 << 22
sieve = np.ones(N + 1, bool); sieve[:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]: sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
def lam(maxk):                       # Lambda restricted to p^k, k <= maxk
    L = np.zeros(N + 1)
    for p in primes:
        q, k = int(p), 1
        while q <= N and k <= maxk:
            L[q] = np.log(p); q *= int(p); k += 1
    return L
res = np.arange(N + 1) % 9
unit = (res % 3 != 0)
a = [pow(2, j, 9) for j in range(6)]
def energy(L, X):
    b = L.copy(); b[2::2] -= 2 * L[1:N//2 + 1]
    tot = 0.0
    for j in range(6):
        S = np.cumsum(np.where(res == a[(j + 1) % 6], b, 0.0))
        tot += 0.5 * np.sum(S[2*X:4*X] ** 2)
    diag = 0.5 * np.sum(np.cumsum(np.where(unit, b * b, 0.0))[2*X:4*X])
    return tot, diag
Ls = {k: lam(k) for k in (1, 2, 3, 99)}
print("X      E1/X^2  E2/X^2  E3/X^2  Efull/X^2 | (E2-E1)/X^2 (E3-E2)/X^(5/3) | Diag/X^2 Diag/(X^2 lnX) Off/X^2")
for e in range(12, 21):
    X = 1 << e
    E = {k: energy(L, X) for k, L in Ls.items()}
    d = E[99][1]
    print(f"2^{e:<3} {E[1][0]/X**2:7.3f} {E[2][0]/X**2:7.3f} {E[3][0]/X**2:7.3f} {E[99][0]/X**2:8.3f} |"
          f" {(E[2][0]-E[1][0])/X**2:9.3f} {(E[3][0]-E[2][0])/X**(5/3):12.3f} |"
          f" {d/X**2:8.3f} {d/(X**2*np.log(X)):9.3f} {(E[99][0]-d)/X**2:9.3f}")
# zeta mode: diagonal zero sum M = sum_rho |1 - 2^{1-rho}|^2/|rho|^2 ; predicted E_0/X^2 ~ M/2
mp.mp.dps = 15
T = 1000
g = [float(mp.im(mp.zetazero(n))) for n in range(1, T + 1)]
M = 2 * sum((3 - 2 * np.sqrt(2) * np.cos(x * np.log(2))) / (0.25 + x * x) for x in g)
G = g[-1]; tail = 6 * (np.log(G / (2 * np.pi)) + 1) / (2 * np.pi * G)
plain = 2 * sum(1 / (0.25 + x * x) for x in g)
print(f"\nzeta mode: sum_rho 1/|rho|^2 (1000 zeros) = {plain:.5f} (exact 0.04619)")
print(f"zeta mode: M = sum |1-2^(1-rho)|^2/|rho|^2 = {M:.4f} (+tail {tail:.4f}); predicted E_0/X^2 ~ M/2 = {(M+tail)/2:.4f}")
