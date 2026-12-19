import mpmath as mp, cmath, math, sys
mp.mp.dps = 15
q = 9
dlog = {1:0,2:1,4:2,8:3,7:4,5:5}
def chi(k): return [0 if n % 3 == 0 else mp.expjpi(mp.mpf(2*dlog[n % 9]*k)/6) for n in range(q)]
def gauss(c): return mp.fsum(c[n]*mp.expjpi(mp.mpf(2*n)/q) for n in range(q))
which, k, T, h = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
c = chi(k); cb = chi(-k % 6); a = 0 if abs(c[q-1]-1) < 1e-9 else 1
e = gauss(c)/((1j)**a*mp.sqrt(q))
f = (lambda s: mp.dirichlet(s, c)) if which == "L" else (lambda s: mp.dirichlet(s, c) + e*mp.dirichlet(s, cb))
rot = 1/mp.sqrt(e)
def Z(t):
    s = mp.mpc(0.5, t); ph = mp.im(mp.loggamma((s+a)/2)) + (t/2)*mp.log(q/mp.pi)
    v = rot*mp.expj(ph)*f(s); return v
# on-line zeros: sign changes of Re Z (check Im Z small)
online, maxim, t, prev = 0, 0.0, 1.0, None
while t <= T:
    v = Z(t); maxim = max(maxim, abs(float(mp.im(v)))/(abs(float(mp.re(v)))+1e-30) if abs(v) > 1e-8 else maxim)
    sg = mp.re(v) > 0
    if prev is not None and sg != prev: online += 1
    prev = sg; t += h
# total zeros in strip by argument principle
def argcount(s1, s2, t1, t2, n):
    side = [(mp.mpc(s1+(s2-s1)*i/n, t1)) for i in range(n)] + [mp.mpc(s2, t1+(t2-t1)*i/n) for i in range(n)] \
         + [mp.mpc(s2-(s2-s1)*i/n, t2) for i in range(n)] + [mp.mpc(s1, t2-(t2-t1)*i/n) for i in range(n)]
    side.append(side[0]); tot, prev = 0.0, complex(f(side[0]))
    for p in side[1:]:
        v = complex(f(p)); tot += cmath.phase(v/prev); prev = v
    return tot/(2*math.pi)
total = argcount(-0.6, 1.6, 1.0, T + 0.5*h*0 , int(25*T))
print(f"{which} chi_{k} (order {6//math.gcd(k,6)}, a={a}) 1<t<{T}: total zeros {total:.3f}, on critical line {online}, off-line = {total-online:.3f}  [max |Im Z|/|Re Z| = {maxim:.1e}]", flush=True)
