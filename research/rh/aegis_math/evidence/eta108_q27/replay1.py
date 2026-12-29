"""Local replay of the Q27 delta on Lean 4.37.0-rc1 against a lake-built Mathlib/TauCeti
at the same pins. Usage: replay.py BASE_PKG Q27_PKG LAKE_PROJECT WORKDIR JOBS"""
import json,sys,os,re,hashlib,subprocess,time,shutil
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor,FIRST_COMPLETED,wait
B,Q,E,W=map(P,sys.argv[1:5]); JOBS=int(sys.argv[5])
BIN='/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/'
def sha(b):return hashlib.sha256(b).hexdigest()
def log(*a):
  with open(W/'progress.txt','a') as f:print(time.strftime('%H:%M:%S'),*a,file=f,flush=True)
bl=json.load(open(B/'evidence/logs.json'));ql=json.load(open(Q/'evidence/logs.json'))
tau=json.load(open(Q/'evidence/tau-inputs.json'))
src,out,logs=W/'src',W/'out',W/'logs'
for d in (src,out,logs):d.mkdir(parents=True,exist_ok=True)
files={}
for root in [B/'src',Q/'src']:
  for f in root.rglob('*.lean'):files[str(f.relative_to(root))[:-5].replace('/','.')]=f
for n,(path,s) in tau.items():
  files[n]=E/'.lake/packages/TauCeti'/path;assert sha(files[n].read_bytes())==s,n
def imports(f):return re.findall(r'(?m)^import\s+(\S+)',f.read_text())
need,st=set(),list(ql)
while st:
  m=st.pop()
  if m not in need:need.add(m);st+=[i for i in imports(files[m]) if i in files]
rec={**{k:v for k,v in bl.items() if k in need},**ql};assert need<=set(rec)
for m in need:
  d=src/(m.replace('.','/')+'.lean');d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(files[m],d)
  assert sha(d.read_bytes())==rec[m]['lean']['source'],m
deps={m:{i for i in imports(files[m]) if i in need} for m in need}
libs=[str(p) for p in sorted((E/'.lake/packages').glob('*/.lake/build/lib/lean'))]
env=dict(os.environ,LEAN_PATH=':'.join([str(out)]+libs),LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='15')
def run(argv,cwd):
  t=time.time();r=subprocess.run(['bash','-c','ulimit -s 524288; exec "$@"','x',*argv],cwd=cwd,env=env,capture_output=True,text=True)
  return r,round(time.time()-t,1)
def comp(m):
  path=m.replace('.','/')+'.lean';flags=rec[m]['lean']['argv'][1:-3]
  o=out/(path[:-5]+'.olean');o.parent.mkdir(parents=True,exist_ok=True)
  r,dt=run([BIN+'lean',*flags,'-o',str(o),path],src)
  res=dict(module=m,rc=r.returncode,seconds=dt,flags=flags,source=rec[m]['lean']['source'],
    object=sha(o.read_bytes()) if r.returncode==0 and o.exists() else None,
    recordedObject=rec[m]['lean'].get('object'),output=r.stdout+r.stderr)
  (logs/(m+'.compile.json')).write_text(json.dumps(res,indent=1));return res
log('modules',len(need),'jobs',JOBS)
done,failed,running={},set(),{}
with ThreadPoolExecutor(JOBS) as ex:
  while len(done)+len(failed)<len(need):
    for m in sorted(need):
      if m in done or m in failed or m in running.values():continue
      if deps[m]&failed:failed.add(m);log('SKIP',m);continue
      if deps[m]<=set(done) and len(running)<JOBS:running[ex.submit(comp,m)]=m
    if not running:break
    fin,_=wait(running,return_when=FIRST_COMPLETED)
    for f in fin:
      m=running.pop(f);r=f.result()
      if r['rc']==0:done[m]=r
      else:failed.add(m)
      log('COMPILE',m,'rc',r['rc'],r['seconds'],'s','same-object' if r['object']==r['recordedObject'] else 'other-object')
log('compiled',len(done),'failed',len(failed))
def chk(m):
  r,dt=run([BIN+'leanchecker','-v',m],W)
  res=dict(module=m,rc=r.returncode,seconds=dt,replayed=('replaying '+m) in (r.stdout+r.stderr),output=(r.stdout+r.stderr)[-4000:])
  (logs/(m+'.checker.json')).write_text(json.dumps(res,indent=1));return res
with ThreadPoolExecutor(JOBS) as ex:
  for r in ex.map(chk,sorted(done)):log('CHECK',r['module'],'rc',r['rc'],r['seconds'],'s','replaying' if r['replayed'] else 'NO-REPLAY-LINE')
A=W/'audit';A.mkdir(exist_ok=True)
for f in ['AuditHecke.lean','AuditMerge.lean','pathsX.py','pathsY.py']:shutil.copyfile(Q/f,A/f)
for f in ['AuditArtin.lean','AuditEta.lean','AuditMasks.lean']:shutil.copyfile(B/f,A/f)
for tag,py in [('AuditHecke','pathsX.py'),('AuditMerge','pathsY.py')]:
  r,dt=run([BIN+'lean','--trust=0','-j1','--tstack=400000','-DwarningAsError=true','-DautoImplicit=false',tag+'.lean'],A)
  (A/(tag+'.log')).write_text(r.stdout);(A/(tag+'.err')).write_text(r.stderr)
  log('AUDIT',tag,'rc',r.returncode,dt,'s')
  if r.returncode==0:
    p=subprocess.run(['python3','-I',py,tag],cwd=A,capture_output=True,text=True)
    log('PATHS',tag,'rc',p.returncode,p.stderr[-300:])
    t=A/(tag+'.tsv')
    if t.exists():log('TSV',tag,t.stat().st_size,sha(t.read_bytes()));t.unlink()
log('END')
