# Test: for split p (p = 1 mod 3), p = a^2 + 3b^2 with a = 1 mod 3 (a_p = 2a):
#   p == a^2 (mod 9)  <=>  3 | b  <=>  2 is a cubic residue mod p   (Gauss: p = x^2 + 27y^2 iff 2 is a cube)
import numpy as np, math
X = 10**7
sv = np.ones(X+1, bool); sv[:2] = False
for i in range(2, int(X**.5)+1):
    if sv[i]: sv[i*i::i] = False
bad = tot = cubes = 0
for b in range(0, int(math.isqrt(X//3))+2):
    for a in range(-math.isqrt(X)-1, math.isqrt(X)+2):
        if a % 3 != 1: continue
        p = a*a + 3*b*b
        if p > X or p % 3 != 1 or not sv[p]: continue
        tot += 1
        vortex = (p - a*a) % 9 == 0
        cube = pow(2, (p-1)//3, p) == 1
        cubes += cube
        bad += vortex != cube
print(f"split primes <= {X}: {tot}; 2 is a cube for {cubes} ({cubes/tot:.4f}); mismatches vortex-vs-cube: {bad}")
