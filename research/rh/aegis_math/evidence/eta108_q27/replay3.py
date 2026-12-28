"""Stage 2 of the local replay (after replay2.py, same WORKDIR): the base audits, the base's
MaximalUnramified correction (its overlay.py), the alternate audits, and optionally leanchecker
on the base TauCeti modules. Usage: replay3.py BASE_PKG Q27_PKG WORKDIR RECEIPTS JOBS [--check-tau]"""
import json,sys,os,hashlib,subprocess,time,shutil
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor
B,Q,W,R=map(P,sys.argv[1:5]);JOBS=int(sys.argv[5]);CHECK_TAU='--check-tau' in sys.argv
BIN='/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'
MU='TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified'
def fsha(p):
  h=hashlib.sha256()
  with open(p,'rb') as f:
    for c in iter(lambda:f.read(1<<20),b''):h.update(c)
  return h.hexdigest()
def log(*a):
  with open(R/'progress3.txt','a') as f:print(time.strftime('%H:%M:%S'),*a,file=f,flush=True)
out,mobj,corr=W/'out',W/'mobj',W/'correction'
env0=dict(os.environ,LEAN_PATH=f'{out}:{mobj}',LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='15',PATH=BIN+':'+os.environ['PATH'])
envc=dict(env0,LEAN_PATH=f'{corr}:{out}:{mobj}')
def run(argv,cwd,env,timeout=None):
  t=time.time()
  try:r=subprocess.run(['bash','-c','ulimit -s 524288; exec "$@"','x',*argv],cwd=cwd,env=env,capture_output=True,text=True,timeout=timeout);rc,o=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired:rc,o=-999,'TIMEOUT'
  return rc,o,round(time.time()-t,1)
def sig(t):return sorted(x.strip() for x in t.split('UNION ')[0].split('CHECKED_TYPE ')[1:])
def audit(tag,A,py,env,expdir,fields):
  rc,o,dt=run([BIN+'/lean','--trust=0','-j1','--tstack=400000','-DwarningAsError=true','-DautoImplicit=false',tag+'.lean'],A,env)
  (R/(tag+'.log')).write_text(o);r=dict(rc=rc,seconds=dt,sorryAx='sorryAx' in o)
  if rc==0:
    p=subprocess.run(['python3','-I',py,tag],cwd=A,capture_output=True,text=True);r['pathsRc']=p.returncode
    r['typesSame']=sig(o)==sig((expdir/(tag+'.log')).read_text())
    if p.returncode==0:
      exp=json.load(open(expdir/(tag+'.json')));seen=json.load(open(A/(tag+'.json')))
      r['roots']=len(seen);r['rootsSame']=set(exp)==set(seen)
      r['fieldMismatches']=[(k,f) for k in exp for f in fields if k in seen and exp[k][f]!=seen[k][f]][:20]
      r['jsonIdentical']=fsha(A/(tag+'.json'))==fsha(expdir/(tag+'.json'))
    t=A/(tag+'.tsv')
    if t.exists():r['tsvSha']=fsha(t);t.unlink()
  log('AUDIT',tag,r);return r
res={}
F5=['constants','axioms','sortedNamesSha256','sensitive','rootOwner']
F6=['rootOwner','axioms','constants','sortedNamesSha256','upstreamNewLib','sensitive']
A=W/'audit_base';A.mkdir(exist_ok=True)
for f in ['AuditEta.lean','AuditMasks.lean','AuditArtin.lean','AuditOverlay.lean','paths.py']:shutil.copyfile(B/f,A/f)
for tag in ['AuditEta','AuditMasks','AuditArtin']:res[tag]=audit(tag,A,'paths.py',env0,B/'evidence',F5)
for f in ['explicit.patch','BindTau.lean']:shutil.copyfile(B/f,W/f)
if not (W/'evidence').exists():(W/'evidence').symlink_to(B/'evidence')
rc,o,dt=run(['python3','-I',str(B/'overlay.py')],W,env0);(R/'overlay.log').write_text(o)
res['overlay']=dict(rc=rc,seconds=dt,changed=[l for l in o.splitlines() if l.startswith(('changed','new'))][:10],replayed=('replaying '+MU) in o)
log('OVERLAY',res['overlay'])
if rc==0:
  res['AuditOverlay']=audit('AuditOverlay',A,'paths.py',envc,B/'evidence',F5)
  A2=W/'audit'
  for f in ['AuditProof.lean','AuditAlt.lean']:shutil.copyfile(Q/f,A2/f)
  res['AuditProof']=audit('AuditProof',A2,'pathsX.py',envc,Q/'evidence',F6)
  res['AuditAlt']=audit('AuditAlt',A2,'pathsY.py',envc,Q/'evidence',F6)
json.dump(res,open(R/'summary3.json','w'),indent=1)
if CHECK_TAU:
  mods=[m for m in json.load(open(B/'evidence/logs.json')) if m.startswith('TauCeti.') and m!=MU]
  def chk(m):
    rc,o,dt=run([BIN+'/leanchecker','-v',m],W,env0,timeout=7200)
    return dict(module=m,rc=rc,seconds=dt,replayed=('replaying '+m) in o,outputSha=hashlib.sha256(o.encode()).hexdigest())
  cs=[]
  with ThreadPoolExecutor(JOBS) as ex:
    for i,r in enumerate(ex.map(chk,mods)):
      cs.append(r)
      if r['rc']!=0 or not r['replayed']:log('CHECK-FAIL',r['module'],r['rc'])
      if i%200==0:log('CHECK',i,r['module'],r['seconds'])
  json.dump(dict(checked=len(cs),ok=sum(1 for r in cs if r['rc']==0 and r['replayed']),
    fail=[r['module'] for r in cs if r['rc']!=0 or not r['replayed']],totalSeconds=round(sum(r['seconds'] for r in cs),1),
    results=cs),open(R/'tauchecks.json','w'),indent=1)
  log('TAU-CHECKS',len(cs),sum(1 for r in cs if r['rc']==0 and r['replayed']))
log('END3')
