import numpy as np
from math import gcd
def v2(n):
    c=0
    while n%2==0: n//=2; c+=1
    return c
worst=[]
for d in range(1,61):
    for e in range(d,61):
        L=2*d*e//gcd(d,e)
        n=np.arange(L)
        s=((-1)**(n//d))*((-1)**(n//e))
        m=(gcd(d,e)**2/(d*e)) if v2(d)==v2(e) else 0.0
        dev=np.abs(np.cumsum(s)-m*np.arange(1,L+1)).max()
        worst.append((dev/d, dev/(d*d), dev, d, e))
worst.sort(reverse=True)
print("max dev/min(d,e):", worst[0])
print("top 5:", worst[:5])
# growth: max dev over pairs with min=d
import collections
by=collections.defaultdict(float)
for r,_,dev,d,e in worst: by[d]=max(by[d],dev)
print([ (d, round(by[d],1)) for d in (1,2,5,10,20,30,40,50,60)])
