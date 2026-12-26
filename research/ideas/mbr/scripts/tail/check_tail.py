"""Independent exact check of the MBR tail bound for a_2..a_6 = (-1,-1,0,-1,1/5), T = 1000.
r(n) = 1 + sum_d a_d u_d(n), u_d(n) = (n mod d)/d.  Claim:
  |sum_{n>T} r(n)^2/(n(n+1)) - U/(T+1)| <= J/((T+1)(T+2)),
  U = mean_period r^2,  J = 1/2 sum |a_d| d + 1/4 sum_{d,e} |a_d a_e| lcm(d,e)  (ordered pairs, incl. d=e)."""
from fractions import Fraction as F
from math import gcd, lcm
import mpmath as mp
mp.mp.dps = 40

a = {2: F(-1), 3: F(-1), 4: F(0), 5: F(-1), 6: F(1, 5)}
T = 1000
L = 1
for d in a: L = lcm(L, d)
r = lambda n: 1 + sum(c * F(n % d, d) for d, c in a.items())

print("sum a_d/d =", sum(c / d for d, c in a.items()))
U = sum(r(n) ** 2 for n in range(L)) / L
print("period L =", L, " U =", U)

# covariance formula check over all pairs d,e <= 30
bad = 0
for d in range(1, 31):
    for e in range(1, 31):
        P = lcm(d, e)
        ud = [F(n % d, d) for n in range(P)]; ue = [F(n % e, e) for n in range(P)]
        md, me = sum(ud) / P, sum(ue) / P
        cov = sum((x - md) * (y - me) for x, y in zip(ud, ue)) / P
        bad += cov != F(gcd(d, e) ** 2 - 1, 12 * d * e)
print("Cov(u_d,u_e) = (gcd^2-1)/(12de) failures for d,e <= 30:", bad)

# U from the covariance formula (signed, no absolute values)
mean = lambda d: F(d - 1, 2 * d)
U2 = 1 + 2 * sum(c * mean(d) for d, c in a.items()) + sum(
    a[d] * a[e] * (F(gcd(d, e) ** 2 - 1, 12 * d * e) + mean(d) * mean(e)) for d in a for e in a)
print("U via covariance formula =", U2, " equal:", U2 == U)

J = F(1, 2) * sum(abs(c) * d for d, c in a.items()) + F(1, 4) * sum(
    abs(a[d] * a[e]) * lcm(d, e) for d in a for e in a)
print("J =", J, "=", float(J))

# exact window deviation: max over windows of |sum (r^2 - U)| = max S - min S over one period
S, s = [F(0)], F(0)
for n in range(1, L + 1):
    s += r(n) ** 2 - U; S.append(s)
assert S[-1] == 0
Jex = max(S) - min(S)
print("exact window sup J* = max S - min S =", Jex, "=", float(Jex))

# exact tail via digamma: sum over residues m of r(m)^2 * sum_{k>=0} [1/(n) - 1/(n+1)], n = start..
def tail(T):
    tot = mp.mpf(0)
    for m in range(T + 1, T + 1 + L):          # first representative of each residue above T
        tot += mp.mpf(r(m) ** 2) * (mp.digamma(mp.mpf(m + 1) / L) - mp.digamma(mp.mpf(m) / L)) / L
    return tot
tl = tail(T)
den = (T + 1) * (T + 2)
old = (1 + sum(abs(c) for c in a.values())) ** 2 / F(T + 1)
print(f"exact tail                    = {mp.nstr(tl, 12)}")
print(f"old bound sup r^2/(T+1)       = {float(old):.7f}   (sup|r| bound (1+sum|a|)^2)")
print(f"new bound U/(T+1)+J/den       = {float(U / (T + 1) + J / den):.8f}")
print(f"with exact J*: U/(T+1)+J*/den = {float(U / (T + 1) + Jex / den):.9f}")
print(f"|tail - U/(T+1)| = {mp.nstr(abs(tl - mp.mpf(U) / (T + 1)), 6)}  <=  J/den = {float(J / den):.3e}  and J*/den = {float(Jex / den):.3e}:",
      abs(tl - mp.mpf(U) / (T + 1)) <= mp.mpf(Jex) / den)
print("ratio old/new(J*) =", float(old / (U / (T + 1) + Jex / den)))
