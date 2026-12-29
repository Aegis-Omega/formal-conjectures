import numpy as np
def mobius_upto(N):
    mu=np.ones(N+1,np.int64); mu[0]=0
    isp=np.ones(N+1,bool); isp[:2]=False
    for p in range(2,N+1):
        if isp[p]:
            isp[2*p::p]=False
            mu[p::p]*=-1
            mu[p*p::p*p]=0
    return mu
NMAX=1<<20
mu=mobius_upto(NMAX)
w=mu*np.log(np.maximum(np.arange(NMAX+1),1))
W=np.cumsum(w)                       # W[y] = sum_{d<=y}
rng=np.random.default_rng(1)
sg=rng.choice([-1,1],NMAX+1)*(mu!=0)  # random-sign control, same support
Wr=np.cumsum(sg*np.log(np.maximum(np.arange(NMAX+1),1)))
def comps(Wa,X,R):
    n=np.arange(X,2*X)
    qmax=(4*X)//R+2
    C={}
    for q in range(1,qmax+1,2):          # only odd quotients survive (floor mod 2)
        tot=np.zeros(len(n))
        for m,sgn in ((2*n,-1.0),(n,+1.0)):   # H = B(2n)-B(n), B = -sum ...
            hi=m//q; lo=np.maximum(R, m//(q+1))
            tot+=sgn*np.where(hi>lo, Wa[hi]-Wa[lo], 0.0)
        if np.any(tot): C[q]=tot
    return C
print(" X       R   #q   E_large/X^2  diag_share  adj_corr(q,q+2)  sum|offdiag|/E   | random: E/X^2  diag_share")
for k in range(12,19):
    X=1<<k; R=int(round(X**(2/3)))
    out=[]
    for Wa in (W,Wr):
        C=comps(Wa,X,R); qs=sorted(C)
        M=np.array([C[q] for q in qs]); G=M@M.T
        E=G.sum(); diag=np.trace(G)
        adj=[G[i,i+1]/np.sqrt(G[i,i]*G[i+1,i+1]) for i in range(len(qs)-1) if G[i,i]>0 and G[i+1,i+1]>0]
        out.append((len(qs),E/X**2,diag/E,np.mean(adj) if adj else 0,(np.abs(G).sum()-diag)/E))
    a,b=out
    print(f"2^{k:<3d} {R:6d} {a[0]:4d}   {a[1]:9.4f}   {a[2]:8.4f}     {a[3]:+.4f}          {a[4]:8.3f}      | {b[1]:9.4f}   {b[2]:8.4f}")
