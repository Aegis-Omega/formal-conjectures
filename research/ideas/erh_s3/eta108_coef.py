N=3000
c=[0]*(N+1); c[1]=1
def mul_one_minus(c,k):
    for i in range(N,k-1,-1): c[i]-=c[i-k]
for n in range(1,N//6+1):
    mul_one_minus(c,6*n)
    if 18*n<=N: mul_one_minus(c,18*n)
def primerange(a,b):
    return [p for p in range(max(a,2),b) if all(p%d for d in range(2,int(p**0.5)+1))]
bad=0
for p in primerange(2,N):
    if p%3==2 or p==3 or p==2: pred=0
    else: pred=2 if pow(2,(p-1)//3,p)==1 else -1
    if c[p]!=pred: bad+=1; print("bad",p,c[p],pred)
print("primes checked, bad =",bad)
# multiplicativity check
from math import gcd
badm=sum(1 for m in range(1,60) for n in range(1,60) if m*n<=N and gcd(m,n)==1 and c[m*n]!=c[m]*c[n])
print("multiplicativity bad =",badm, "first coeffs", c[1:40])
