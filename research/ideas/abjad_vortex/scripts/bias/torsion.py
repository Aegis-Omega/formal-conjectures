# D36 side: m-torsion of E(F_p), E: y^2 = x^3 + 1, split p = a^2 + 3b^2 (a = 1 mod 3, a_p = 2a).
# CM prediction: E(F_p)[m] = (Z/m)^2  <=>  Frobenius alpha = (a+b) + 2b*omega = 1 mod m  <=>  m | 2b and m | a+b-1.
import math
def isp(n): return n > 1 and all(n % q for q in range(2, int(n**.5)+1))
def add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2 and (y1 + y2) % p == 0: return None
    l = (3*x1*x1 * pow(2*y1, -1, p)) % p if P == Q else ((y2-y1) * pow(x2-x1, -1, p)) % p
    x3 = (l*l - x1 - x2) % p
    return (x3, (l*(x1-x3) - y1) % p)
def mul(k, P, p):
    R = None
    while k:
        if k & 1: R = add(R, P, p)
        P = add(P, P, p); k >>= 1
    return R
rows = []
for b in range(0, 40):
    for a in range(-80, 81):
        if a % 3 != 1: continue
        p = a*a + 3*b*b
        if 7 < p < 2500 and isp(p): rows.append((p, a, b))
bad = 0; checked = 0
for p, a, b in rows:
    sq = {}
    for y in range(p): sq.setdefault(y*y % p, []).append(y)
    pts = [(x, y) for x in range(p) for y in sq.get((x**3 + 1) % p, [])]
    assert p - len(pts) == 2*a          # a_p = p + 1 - (#affine + 1)
    for m in (2, 3, 4, 6, 9, 12, 18, 36):
        tors = 1 + sum(1 for P in pts if mul(m, P, p) is None)
        pred = (2*b) % m == 0 and (a + b - 1) % m == 0
        checked += 1
        if (tors == m*m) != pred: bad += 1; print("MISMATCH", p, a, b, m, tors)
print(f"primes {len(rows)}, (p,m) checks {checked}, mismatches {bad}")
