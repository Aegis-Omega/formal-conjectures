import mpmath as mp, cmath, math, sys
mp.mp.dps = 20
q=9; dlog={1:0,2:1,4:2,8:3,7:4,5:5}
def chi(k): return [0 if n%3==0 else mp.expjpi(mp.mpf(2*dlog[n%9]*k)/6) for n in range(q)]
def gauss(c): return mp.fsum(c[n]*mp.expjpi(mp.mpf(2*n)/q) for n in range(q))
k=int(sys.argv[1]); c=chi(k); cb=chi(-k%6); a=0 if abs(c[q-1]-1)<1e-9 else 1
e=gauss(c)/((1j)**a*mp.sqrt(q)); f=lambda s: mp.dirichlet(s,c)+e*mp.dirichlet(s,cb)
def cnt(s1,s2,t1,t2,n=300):
    side=[mp.mpc(s1+(s2-s1)*i/n,t1) for i in range(n)]+[mp.mpc(s2,t1+(t2-t1)*i/n) for i in range(n)]+[mp.mpc(s2-(s2-s1)*i/n,t2) for i in range(n)]+[mp.mpc(s1,t2-(t2-t1)*i/n) for i in range(n)]
    side.append(side[0]); tot,prev=0.0,complex(f(side[0]))
    for p in side[1:]:
        v=complex(f(p)); tot+=cmath.phase(v/prev); prev=v
    return round(tot/(2*math.pi))
for s1,s2 in ((0.52,1.6),(-0.6,0.48)):
    for t1 in range(1,100,5):
        m=cnt(s1,s2,t1,t1+5)
        if m:
            z=mp.findroot(f, mp.mpc((s1+s2)/2 if s1>0 else 0.2, t1+2.5)) if False else None
            # refine: grid search for min |f| then Newton
            best=min(((abs(f(mp.mpc(x/100,t1+y/20))),x,y) for x in range(int(s1*100),int(s2*100)+1,4) for y in range(0,101,2)))
            z=mp.findroot(f, mp.mpc(best[1]/100, t1+best[2]/20))
            print(f"chi_{k}: {m} zero(s) in [{s1},{s2}]x[{t1},{t1+5}] -> rho = {mp.nstr(z,10)}, |f(rho)|={mp.nstr(abs(f(z)),3)}", flush=True)
