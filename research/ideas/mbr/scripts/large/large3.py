import numpy as np
with open('large.py') as _f:
    exec(_f.read().split("rng=")[0])
rng=np.random.default_rng(7)
sgn=rng.choice([-1,1],NMAX+1)*(mu!=0)
lg=np.log(np.maximum(np.arange(NMAX+1),1))
def piece(coef,X,a,b):
    # sum_{a<d<=b} coef[d]*( (floor(n/d)%2) - (floor(2n/d)%2) ),  n in [X,2X)  (= H restricted to d in (a,b])
    n=np.arange(X,2*X); out=np.zeros(X)
    for d in range(a+1,b+1):
        c=coef[d]
        if c: out+=c*(((n//d)&1)-(((2*n)//d)&1))
    return out
print(" X     R    | E_large/X^2 : (R,X^.8]  (X^.8,X/2]  (X/2,4X) | sum-of-pieces/E  | random E_large/X^2, sum/E")
for k in range(12,17):
    X=1<<k; R=int(round(X**(2/3))); c8=int(X**0.8)
    cuts=[R,c8,X//2,4*X]
    for nm,cf in (("mu",mu*lg),("rnd",sgn*lg)):
        P=[piece(cf,X,cuts[i],cuts[i+1]) for i in range(3)]
        L=sum(P); E=L@L
        es=[p@p/X**2 for p in P]
        if nm=="mu": s=f"2^{k:<3d} {R:5d} | {E/X**2:9.4f}   : {es[0]:8.3f} {es[1]:10.3f} {es[2]:10.3f} | {sum(p@p for p in P)/E:8.3f}"
        else: s+=f"         | {E/X**2:9.3f}, {sum(p@p for p in P)/E:6.3f}"
    print(s)
