# Refine zeros of Z(t)=Re(eps^{-1/2} Lambda(1+it)) near t and -t: does L(E x chi) share zeros with L(E x chibar)?
import mpmath as mp, sys
from multiprocessing import Pool
import zeros as Z
mp.mp.dps = 40
rot = Z.EPS**(-0.5)
f = lambda t: (rot*Z.both(mp.mpc(1, t))[0]).real
def ref(t0):
    try: return t0, mp.findroot(f, (mp.mpf(t0)-0.06, mp.mpf(t0)+0.06), solver='anderson', tol=mp.mpf(10)**-25)
    except Exception as e: return t0, None
if __name__ == "__main__":
    cands = [12.32, 13.57, 17.68, 20.07, 22.23, 26.07, 1.18, 3.12]
    jobs = [x for t in cands for x in (t, -t)]
    with Pool(4) as P: res = dict(P.map(ref, jobs))
    for t in cands:
        a, b = res[t], res[-t]
        print(f"t~{t}: zero of L(E x chi) at {mp.nstr(a,15) if a else None}; at -t (=> L(E x chibar) zero at) {mp.nstr(-b,15) if b else None}; diff {mp.nstr(abs(a+b),3) if a and b else '-'}")
