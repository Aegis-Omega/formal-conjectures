# Zeros of Lambda(s) for L(E (x) chi, s), E: y^2=x^3+1, chi cubic mod 9 (k=2); N=324, eps=e^{-2 pi i/9} (from feq.py).
# Lambda(s) = sum a_n x_n^{-s} G(s,x_n) + eps sum conj(a_n) x_n^{-(2-s)} G(2-s,x_n),  x_n = 2 pi n / sqrt N.
# Control (no Euler product, same FE type): D(s) = Lambda(s) + eps*Lambda_dual(s);  D(2-s)=D(s), eps^{-1/2} D real on Re s=1.
import mpmath as mp, pickle
from multiprocessing import Pool
from coeffs_mp import coeffs_mp
mp.mp.dps = 40
K, N, NMAX = 2, 324, 450
EPS = mp.expjpi(mp.mpf(-2)/9)
A = coeffs_mp(K, NMAX)
X = [None] + [2*mp.pi*n/mp.sqrt(N) for n in range(1, NMAX+1)]
def both(s):
    s = mp.mpc(s); L = Ld = mp.mpc(0)
    for n in range(1, NMAX+1):
        if abs(A[n]) < mp.mpf(10)**-30: continue
        g1 = X[n]**(-s) * mp.gammainc(s, X[n]); g2 = X[n]**(s-2) * mp.gammainc(2-s, X[n])
        L  += A[n]*g1 + EPS*A[n].conjugate()*g2
        Ld += A[n].conjugate()*g1 + EPS.conjugate()*A[n]*g2
    return L, L + EPS*Ld
def norm(s):  # remove Gamma decay so values are O(1)
    return 1/abs(mp.gamma(s)*(mp.sqrt(N)/(2*mp.pi))**(-s))
if __name__ == "__main__":
    T, h = 30, mp.mpf('0.05')
    ts = [-T + h*i for i in range(int(2*T/h)+1)]
    rot = EPS**(-0.5)
    pts_line = [mp.mpc(1, t) for t in ts]
    # rectangle sigma in [-2,4], |t|<=T (counterclockwise)
    sl, sr = -2, 4; hv = mp.mpf('0.05'); hh = mp.mpf('0.1')
    bottom = [mp.mpc(sl + hh*i, -T) for i in range(int((sr-sl)/hh))]
    right  = [mp.mpc(sr, -T + hv*i) for i in range(int(2*T/hv))]
    top    = [mp.mpc(sr - hh*i, T) for i in range(int((sr-sl)/hh))]
    left   = [mp.mpc(sl, T - hv*i) for i in range(int(2*T/hv))]
    rect = bottom + right + top + left
    with Pool(4) as P:
        line = P.map(both, pts_line, chunksize=8)
        rv = P.map(both, rect, chunksize=8)
    out = {"ts": ts, "line": line, "rect": rect, "rv": rv}
    with open("zeros_k2_mp.pkl", "wb") as fh: pickle.dump(out, fh)
    for j, name in ((0, "L(E x chi)"), (1, "control D")):
        Z = [rot*v[j] for v in line]
        imr = max(abs(z.imag)/(abs(z.real)+mp.mpf(10)**-60) for z in Z if abs(z.real) > 0)
        sgn = [mp.sign(z.real) for z in Z]
        zs = [float((ts[i]+ts[i+1])/2) for i in range(len(ts)-1) if sgn[i]*sgn[i+1] < 0]
        args = [mp.arg(v[j]) for v in rv]; tot = 0
        for i in range(len(args)):
            d = args[(i+1) % len(args)] - args[i]
            d = (d + mp.pi) % (2*mp.pi) - mp.pi
            tot += d
        maxjump = max(abs(((args[(i+1)%len(args)]-args[i]+mp.pi) % (2*mp.pi)) - mp.pi) for i in range(len(args)))
        print(f"{name}: |t|<{T}: total zeros (arg principle) = {mp.nstr(tot/(2*mp.pi),6)}, on line (sign changes) = {len(zs)}, "
              f"max |Im Z/Re Z| = {mp.nstr(imr,3)}, max arg step = {mp.nstr(maxjump,3)}")
        print("   line zeros t:", [round(z, 2) for z in zs])
