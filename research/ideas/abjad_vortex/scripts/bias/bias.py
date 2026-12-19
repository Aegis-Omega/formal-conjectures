# Hecke angles of E: y^2=x^3+1 (36a1) on split primes p = 1 mod 3, sorted by vortex class p mod 9.
# a_p = 2a where p = a^2 + 3b^2, a = 1 mod 3 (checked: a_7=-4, a_43=8; cross-checked vs point counts below).
# a_p = 2 sqrt(p) cos(theta_p). Hecke predicts theta_p uniform on [0,2pi) in every class (characters psi^m * chi(N) are distinct).
import numpy as np, math, sys
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
sv = np.ones(X+1, bool); sv[:2] = False
for i in range(2, int(X**.5)+1):
    if sv[i]: sv[i*i::i] = False
P = np.nonzero(sv)[0]; P = P[(P % 3 == 1)]
# a from p = a^2 + 3 b^2
amax = int(math.isqrt(X)) + 1
ap = {}
for b in range(0, int(math.isqrt(X//3))+2):
    a = np.arange(-amax, amax+1); n = a*a + 3*b*b
    ok = (n <= X) & (a % 3 == 1)
    for aa, nn in zip(a[ok], n[ok]):
        if sv[nn] and nn % 3 == 1: ap[int(nn)] = 2*int(aa)
assert all(int(p) in ap for p in P)
# cross-check with point counts for small p
def ap_count(p):
    x = np.arange(p, dtype=np.int64); v = (x*x % p * x + 1) % p
    sq = np.zeros(p, np.int64); sq[(x*x) % p] = 1; leg = 2*sq-1; leg[0] = 0
    return -int(leg[v].sum())
assert all(ap[int(p)] == ap_count(int(p)) for p in P[:300])
A = np.array([ap[int(p)] for p in P], float); Pf = P.astype(float)
lam = A/np.sqrt(Pf)                      # = 2 cos theta
th = np.arccos(np.clip(lam/2, -1, 1))   # theta in [0,pi]; sign of sin not determined by a_p alone
cls = P % 9
print(f"split primes p<={X}: {len(P)}")
print("class  count   mean(2cos th)   mean(2cos 2th)  mean(2cos 3th)  mean(2cos 6th)   [uniform: 0, 0, 0, 0 ; std err ~ 1.4/sqrt(n)]")
for c in (1, 4, 7):
    m = cls == c; n = m.sum()
    mom = [np.mean(2*np.cos(k*th[m])) for k in (1, 2, 3, 6)]
    print(f"  {c}   {n:7d}   " + "   ".join(f"{v:+.5f}" for v in mom) + f"   (se {1.4/np.sqrt(n):.5f})")
# Chebyshev-type bias: S_c(x) = sum_{p<=x, p=c mod 9} lam_p log p / sqrt p, normalized by log x
print("bias S_c(x)/log x = sum_{p<=x,p=c(9)} lam_p log p/sqrt p / log x:")
for x in (10**4, 10**5, 10**6, X):
    m0 = Pf <= x
    row = [np.sum(lam[m0 & (cls == c)]*np.log(Pf[m0 & (cls == c)])/np.sqrt(Pf[m0 & (cls == c)]))/math.log(x) for c in (1, 4, 7)]
    tot = np.sum(lam[m0]*np.log(Pf[m0])/np.sqrt(Pf[m0]))/math.log(x)
    print(f"  x={x:>9d}: c=1 {row[0]:+.4f}  c=4 {row[1]:+.4f}  c=7 {row[2]:+.4f}  | all split {tot:+.4f}")
# where does a_p mod 9 / class interact? exact congruence check: a = 1 mod 3 fixed; distribution of a mod 9 per class
print("joint table: class p mod 9  vs  a mod 9 (a_p = 2a):")
aa = (A/2).astype(int) % 9
for c in (1, 4, 7):
    m = cls == c
    print(f"  p={c}:", {r: int(np.sum(aa[m] == r)) for r in (1, 4, 7)})
