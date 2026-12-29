"""Numerical check of nine_margin: Im mellin(phi)(s) >= 527/15000*(2 Re s-1)*exp(-4a) on
1/2<Re s<=1, 5/4<=Im s<=9/4, phi(t)=sum c(m) exp(-a m t), sum c(m) q^m = q prod (1-q^6n)(1-q^18n),
a = 2 pi/sqrt 108. Uses Im M(s) = int_1^oo phi(t)(t^(s-1)... ) (Fricke fold)."""
import mpmath as mp, json, sys
mp.mp.dps=30
M=220
c=[0]*(M+1); c[1]=1
for n in range(1,M+1):
  for k in (6*n,18*n):
    if k>M:continue
    for m in range(M,k-1,-1): c[m]-=c[m-k]
a=2*mp.pi/mp.sqrt(108)
phi=lambda t: mp.fsum(c[m]*mp.e**(-a*m*t) for m in range(1,M+1) if c[m])
cuts=[1,1.25,1.5,2,2.5,3,4,5,6,8,10,12,16,20,24,32,48,64,96,128,200]
def M_full(s): return mp.quad(lambda t: phi(t)*(t**(s-1)+t**(-s)),cuts)
def im_M(sig,tau): return mp.quad(lambda t: phi(t)*(t**(sig-1)-t**(-sig))*mp.sin(tau*mp.log(t)),cuts)
# normalisation check at s=3 against Gamma(3) a^-3 sum c(m) m^-3
lhs=M_full(mp.mpf(3)); rhs=mp.gamma(3)*a**-3*mp.fsum(c[m]*mp.mpf(m)**-3 for m in range(1,M+1) if c[m])
out={'check_s3_rel':float(abs(lhs-rhs)/abs(rhs))}
bound=mp.mpf(527)/15000
rows=[];worst=None
for d in ['1e-6','1e-3','0.01','0.05','0.1','0.2','0.3','0.4','0.5']:
  sig=mp.mpf('0.5')+mp.mpf(d)
  for k in range(17):
    tau=mp.mpf('1.25')+k*mp.mpf('0.0625')
    v=im_M(sig,tau); sc=(2*sig-1)*mp.e**(-4*a); r=v/sc
    rows.append([float(sig),float(tau),float(v),float(r)])
    if worst is None or r<worst[3]: worst=[float(sig),float(tau),float(v),float(r)]
out.update(points=len(rows),bound_coefficient=float(bound),min_ratio=worst,all_ratios_above_bound=all(r[3]>float(bound) for r in rows))
# where positivity of Im M(sigma+i tau) first fails on a coarse scan beyond 9/4 (information only)
ext=[]
for d in ['0.01','0.25','0.5']:
  sig=mp.mpf('0.5')+mp.mpf(d); first=None
  for k in range(0,41):
    tau=mp.mpf('2.25')+k*mp.mpf('0.025')
    if im_M(sig,tau)<=0: first=float(tau);break
  ext.append([float(sig),first])
out['first_nonpositive_tau_scan_2.25_to_3.25']=ext
out['rows']=rows
json.dump(out,open(sys.argv[1],'w'),indent=1)
print({k:v for k,v in out.items() if k!='rows'})
