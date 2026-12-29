#!/usr/bin/env python3
"""Exact finite checks for primitive frequency grouping and triangular energy.
Not a proof of the analytic tail bound or RH. The common coefficient 2/(pi*i)
is omitted. Exact tests use integer weights, numeric tests use mu*log*bump.
"""
from fractions import Fraction as F
from math import gcd, log, exp, ceil
from collections import defaultdict
import random, json

def mobius(N):
    mu=[0]*(N+1); mu[1]=1; primes=[]; composite=[False]*(N+1)
    for n in range(2,N+1):
        if not composite[n]: primes.append(n); mu[n]=-1
        for p in primes:
            if n*p>N: break
            composite[n*p]=True
            if n%p==0: mu[n*p]=0; break
            mu[n*p]=-mu[n]
    return mu

def direct(weights,H):
    out=defaultdict(F)
    for d,v in weights.items():
        for h in range(1,H+1,2):
            out[F(h,2*d)]+=F(v,h)
            out[F(-h,2*d)]-=F(v,h)
    return {k:v for k,v in out.items() if v}

def grouped(weights,H):
    out={}; D=max(weights)
    for q in range(1,D+1):
        for a in range(1,H+1,2):
            if gcd(a,q)!=1: continue
            v=sum((F(weights.get(g*q,0),g) for g in range(1,min(D//q,H//a)+1,2)),F(0))/a
            if v: out[F(a,2*q)]=v; out[F(-a,2*q)]=-v
    return out

def direct_triangle(coeff,delta):
    return sum((a*b*max(F(0),delta-abs(x-y)) for x,a in coeff.items() for y,b in coeff.items()),F(0))

def sweep_triangle(coeff,delta):
    events=defaultdict(F)
    for x,a in coeff.items(): events[x-delta]+=a; events[x]-=a
    ans=F(0); curr=F(0); prev=None
    for x,v in sorted(events.items()):
        if prev is not None: ans+=(x-prev)*curr*curr
        curr+=v; prev=x
    assert curr==0
    return ans

def prefix_triangle(coeff,delta):
    pts=sorted(coeff.items()); j=0; s=F(0); sx=F(0); ans=F(0)
    for i,(x,a) in enumerate(pts):
        while j<i and x-pts[j][0]>=delta:
            y,b=pts[j];s-=b;sx-=b*y;j+=1
        ans+=delta*a*a+2*a*((delta-x)*s+sx)
        s+=a;sx+=a*x
    return ans

def exact_tests():
    result=[]
    for D,H,X in [(4,5,32),(8,11,64),(16,9,128),(24,13,256),(32,7,512),(48,7,1024)]:
        rng=random.Random(D); mu=mobius(2*D); w={d:mu[d]*(1+rng.randrange(5)) for d in range(D+1,2*D+1)}
        a=direct(w,H); b=grouped(w,H); assert a==b
        delta=F(1,4*X); e=direct_triangle(a,delta); s=sweep_triangle(a,delta); p=prefix_triangle(a,delta)
        assert e==s==p and e>=0
        for q in range(1,2*D+1):
            mass=sum((F(1,g) for g in range(1,2*D//q+1,2) if D<g*q),F(0))
            assert mass<=1
        result.append(dict(D=D,H=H,X=X,frequencies=len(a),exact_triangle=float(e),status='PASS'))
    return result

def low_residual(X,D,kind='mu'):
    # Numerical diagnostic only: factor 2/(pi*i) omitted, as above.
    mu=mobius(2*D); rng=random.Random(1601)
    def weight(d):
        if not D<d<2*D: return 0.
        z=d/D; w=exp(4-1/((z-1)*(2-z)))
        m=mu[d] if kind=='mu' else (rng.choice([-1,1])*abs(mu[d]))
        return m*log(d)*w
    values=[weight(d) for d in range(2*D+1)]
    Q=max(1,int(X**(2/3)))
    while (Q+1)**3<=X**2: Q+=1
    while Q**3>X**2: Q-=1
    pts=[]
    while Q<2*D:
        H=max(1,(Q**3+X**2-1)//X**2)
        for q in range(Q+1,min(2*Q,2*D)+1):
            b=sum(values[g*q]/g for g in range(1,2*D//q+1,2) if D<g*q)
            if not b: continue
            for a in range(1,H+1,2):
                if gcd(a,q)==1:
                    x=a/(2*q); c=b/a; pts.append((x,c)); pts.append((-x,-c))
        Q*=2
    # Endpoint sweep; stable nonnegative sum of squares.
    delta=1/(4*X); events=[]
    for x,c in pts: events.append((x-delta,c)); events.append((x,-c))
    events.sort(); curr=0.; ans=0.; prev=None
    for x,v in events:
        if prev is not None: ans+=(x-prev)*curr*curr
        curr+=v; prev=x
    return dict(X=X,D=D,kind=kind,frequencies=len(pts),triangle_energy=ans,final_balance=curr)

if __name__=='__main__':
    exact=exact_tests(); numeric=[]
    for k in (12,14,16):
        X=2**k; D=int(X**.75)
        for kind in ('mu','random'): numeric.append(low_residual(X,D,kind))
    print(json.dumps({'exact_tests':exact,'numerical_diagnostics':numeric,'scope':'finite identities only; no asymptotic or Lean certification'},indent=2))
