import mpmath as mp, sys
from coeffs import coeffs
mp.mp.dps = 30
def ratio(a, N, y):
    s = mp.sqrt(N); F = H = 0
    for n in range(1, len(a)):
        F += mp.mpc(a[n]) * mp.exp(-2*mp.pi*n/(y*s))
        H += mp.mpc(a[n]).conjugate() * mp.exp(-2*mp.pi*n*y/s)
    return F/(y*y*H)
for k in ():
    a = coeffs(k, 1200)
    for e3 in (2, 3, 4, 5):
        N = 4*3**e3
        r = [ratio(a, N, y) for y in (1.07, 1.2, 1.35)]
        spread = max(abs(r[i]-r[0]) for i in range(3))
        print(f"k={k} N={N:4d}  eps~{mp.nstr(r[0],8)}  |eps|={mp.nstr(abs(r[0]),6)}  spread={mp.nstr(spread,3)}")
print("--- other characters mod 9 ---")
for k in (1, 3, 4, 5):
    a = coeffs(k, 1200)
    for N in (36, 108, 324, 972):
        r = [ratio(a, N, y) for y in (1.07, 1.2, 1.35)]
        sp = max(abs(r[i]-r[0]) for i in range(3))
        if sp < 1e-8: print(f"k={k} N={N} eps={mp.nstr(r[0],10)} arg/2pi={mp.nstr(mp.arg(r[0])/(2*mp.pi),10)} spread={mp.nstr(sp,3)}")
