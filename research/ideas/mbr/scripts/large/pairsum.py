import numpy as np
from math import gcd, log
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
dev={}
RM=160
for d in range(1,RM+1):
    for e in range(d+1,RM+1):
        L=2*d*e//gcd(d,e); n=np.arange(L)
        s=1-2*(((n//d)+(n//e))&1)
        m=(gcd(d,e)**2/(d*e)) if v2(d)==v2(e) else 0.0
        dev[(d,e)]=np.abs(np.cumsum(s)-m*np.arange(1,L+1)).max()
for R in (10,20,40,80,120,160):
    T=sum(v for (d,e),v in dev.items() if e<=R)
    W=sum(d*e for d in range(1,R+1) for e in range(d+1,R+1))
    print(f"R={R:4d}  S=sum dev={T:12.0f}  S/R^3={T/R**3:.4f}  S/(R^3 lnR)={T/(R**3*log(R)):.4f}  S/(sum de)={T/W:.4f}")
