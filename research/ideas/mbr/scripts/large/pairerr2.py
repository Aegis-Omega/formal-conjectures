import numpy as np
from math import gcd
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
best=(0,)
R=90
tot=0.0
for d in range(1,R+1):
    for e in range(d+1,R+1):
        L=2*d*e//gcd(d,e); n=np.arange(L)
        s=1-2*(((n//d)+(n//e))&1)
        m=(gcd(d,e)**2/(d*e)) if v2(d)==v2(e) else 0.0
        dev=np.abs(np.cumsum(s)-m*np.arange(1,L+1)).max()
        r=dev*(e-d)/(d*e)
        if r>best[0]: best=(r,d,e,dev)
print("max dev*(e-d)/(de) for d<e<=%d:"%R, best)
