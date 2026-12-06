import numpy as np, math, sys
N = 10**8
s = np.ones(N+1, dtype=bool); s[:2] = False
for i in range(2, int(N**0.5)+1):
    if s[i]: s[i*i::i] = False
P = np.nonzero(s)[0]
# vortex position = discrete log base 2 mod 9 on (Z/9)^x : cycle 1,2,4,8,7,5
pos9 = {1:0,2:1,4:2,8:3,7:4,5:5}
r9 = P % 9
print("primes <= 1e8:", len(P), " primes in triadic classes {0,3,6}:", P[(r9%3)==0].tolist())
print("\n# pi(x;9,a) along the vortex cycle 1->2->4->8->7->5, deviation from pi(x)/6, units sqrt(x)/log x")
for k in range(3, 9):
    x = 10**k; Q = P[P <= x]; r = Q % 9; tot = len(Q) - int((r % 3 == 0).sum())
    row = []
    for a in (1,2,4,8,7,5):
        c = int((r == a).sum()); row.append(f"{a}:{c}({(c - tot/6)/(math.sqrt(x)/math.log(x)):+.2f})")
    print(f"x=1e{k}", " ".join(row))
# Chebyshev bias: even positions {1,4,7} = squares mod 9; odd {2,8,5} = non-squares
ev = np.isin(r9, [1,4,7]).astype(np.int64); od = np.isin(r9, [2,8,5]).astype(np.int64)
d = np.cumsum(od - ev)
lead = (d[100:] > 0).mean()
print(f"\nChebyshev bias: fraction of primes p (index>100) with #odd-position > #even-position: {lead:.4f}")
print("final difference (odd - even) at 1e8:", int(d[-1]))
# mod 36: (Z/36)^x = C2 x C6
r36 = P % 36
units = [a for a in range(36) if math.gcd(a,36)==1]
tot = len(P) - 2
print("\n# mod 36 classes at 1e8 (count, deviation in sqrt(x)/log x units)")
x = N
print(" ".join(f"{a}:{int((r36==a).sum())}({(int((r36==a).sum())-tot/12)/(math.sqrt(x)/math.log(x)):+.2f})" for a in units))
sq36 = sorted({(a*a)%36 for a in units}); print("squares mod 36 among units:", sq36)
