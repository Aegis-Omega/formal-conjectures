import numpy as np
with open('large3.py') as _f:
    exec(_f.read().split("print(")[0])
N=1<<16
lam=np.zeros(N+1); isp=np.ones(N+1,bool); isp[:2]=False
for p in range(2,N+1):
    if isp[p]:
        isp[2*p::p]=False; q=p
        while q<=N: lam[q]=np.log(p); q*=p
psi=np.cumsum(lam)
X=1<<12; R=int(round(X**(2/3))); n=np.arange(X,2*X)
B=lambda m: psi[m]-2*psi[m//2]
H=B(2*n)-B(n)
full=piece(mu*lg,X,0,4*X)
small=piece(mu*lg,X,0,R)
print("max|H-full|",np.abs(H-full).max())
print("E(H-small)/X^2",((H-small)@(H-small))/X**2, " E(piece large)/X^2",(piece(mu*lg,X,R,4*X)@piece(mu*lg,X,R,4*X))/X**2)
print("mu[1..10]",mu[1:11], "lg[2]",lg[2])
