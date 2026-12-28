"""Rebuild for the review of AEGIS-Q27-AuditEta-diff and AEGIS-AuditEta-59.
Same compile stage as replay2.py (plain lean, recorded argv flags, Mathlib and
dependencies from LAKE_PROJECT checked against the base's evidence/objhashes),
plus the one diagnostic import line in AegisBrauerSeriesV1 used by replay2b.py,
so that the Q27 modules build. No checker, no audits.
Usage: rebuild.py BASE_PKG Q27_PKG LAKE_PROJECT WORKDIR RECEIPTS JOBS"""
import json,sys,os,re,hashlib,subprocess,time,shutil,tarfile
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor,FIRST_COMPLETED,wait
B,Q,E,W,R=map(P,sys.argv[1:6]);JOBS=int(sys.argv[6]);CHECK_TAU='--check-tau' in sys.argv
BIN='/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/'
def fsha(p):
  h=hashlib.sha256()
  with open(p,'rb') as f:
    for c in iter(lambda:f.read(1<<20),b''):h.update(c)
  return h.hexdigest()
R.mkdir(parents=True,exist_ok=True);(R/'mods').mkdir(exist_ok=True);(R/'checks').mkdir(exist_ok=True)
def log(*a):
  with open(R/'progress.txt','a') as f:print(time.strftime('%H:%M:%S'),*a,file=f,flush=True)
bl=json.load(open(B/'evidence/logs.json'));ql=json.load(open(Q/'evidence/logs.json'))
assert not set(bl)&set(ql);rec={**bl,**ql}
tau,src,out,mobj=W/'tau',W/'src',W/'out',W/'mobj'
for d in (tau,src,out,mobj):d.mkdir(parents=True,exist_ok=True)
with tarfile.open(B/'tau-source.tar.xz','r|xz') as t:
  for m in t:
    if not m.isfile():continue
    rel=P(m.name.removeprefix('tau/'));assert not rel.is_absolute() and '..' not in rel.parts,m.name
    d=tau/rel;d.parent.mkdir(parents=True,exist_ok=True);d.write_bytes(t.extractfile(m).read())
for root in [B/'src',Q/'src']:
  for f in root.rglob('*.lean'):
    d=src/f.relative_to(root);d.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,d)
def path_of(m):return m.replace('.','/')+'.lean'
def root_of(m):return tau if m.startswith('TauCeti.') else src
bad=[m for m in rec if fsha(root_of(m)/path_of(m))!=rec[m]['lean']['source']]
log('sources',len(rec),'mismatch',len(bad),bad[:5]);assert not bad
pf=src/'AegisBrauerSeriesV1.lean';pt=pf.read_text();po='import AegisBrauerPrimesV1\n'
assert pt.count(po)==1;pf.write_text(pt.replace(po,po+'import Mathlib.NumberTheory.LSeries.Dirichlet\n'))
log('patched AegisBrauerSeriesV1',fsha(pf))
for pkg in sorted((E/'.lake/packages').iterdir()):
  lib=pkg/'.lake/build/lib/lean'
  if pkg.name=='TauCeti' or not lib.is_dir():continue
  for x in lib.iterdir():
    if not (mobj/x.name).exists():(mobj/x.name).symlink_to(x)
ok=mis=miss=0;mlist=[]
for line in open(B/'evidence/objhashes'):
  h,p=line.rstrip('\n').split(None,1);f=mobj/p.strip()
  if not f.exists():miss+=1;mlist.append(('missing',p))
  elif fsha(f)==h:ok+=1
  else:mis+=1;mlist.append(('differ',p))
log('objhashes ok',ok,'differ',mis,'missing',miss,mlist[:10])
json.dump(dict(ok=ok,differ=mis,missing=miss,first=mlist[:50]),open(R/'objhashes.json','w'),indent=1)
pat=re.compile(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)')
deps={m:{i for i in pat.findall((root_of(m)/path_of(m)).read_text()) if i in rec} for m in rec}
env=dict(os.environ,LEAN_PATH=f'{out}:{mobj}',LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='15')
def run(argv,cwd,timeout=None):
  t=time.time()
  try:r=subprocess.run(['bash','-c','ulimit -s 524288; exec "$@"','x',*argv],cwd=cwd,env=env,capture_output=True,text=True,timeout=timeout);rc,o=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,o=-999,'TIMEOUT'
  return rc,o,round(time.time()-t,1)
def comp(m):
  path=path_of(m);x=rec[m]['lean'];flags=x['argv'][1:-3]
  o=out/(path[:-5]+'.olean');o.parent.mkdir(parents=True,exist_ok=True)
  rc,outp,dt=run([BIN+'lean',*flags,'-o',str(o),path],root_of(m))
  parts={}
  if rc==0:
    for name,h in x['parts'].items():
      f=o.parent/name;parts[name]=(fsha(f)==h) if f.exists() else None
  r=dict(module=m,rc=rc,seconds=dt,recordedSeconds=x.get('elapsed'),flags=flags,
    object=fsha(o) if rc==0 and o.exists() else None,recordedObject=x['object'],parts=parts,output=outp[-3000:])
  (R/'mods'/(m+'.json')).write_text(json.dumps(r,indent=1));return r
done,failed,running={},set(),{}
rdeps={m:set() for m in rec}
for m,ds in deps.items():
  for d in ds:rdeps[d].add(m)
indeg={m:len(deps[m]) for m in rec};ready=[m for m in rec if indeg[m]==0]
def fail(m):
  st=[m]
  while st:
    x=st.pop()
    if x in failed:continue
    failed.add(x);st+=list(rdeps[x])
    if x!=m:log('SKIP',x)
log('compile',len(rec),'modules jobs',JOBS)
with ThreadPoolExecutor(JOBS) as ex:
  while ready or running:
    while ready and len(running)<JOBS:
      m=ready.pop(0)
      if m not in failed:running[ex.submit(comp,m)]=m
    if not running:break
    fin,_=wait(running,return_when=FIRST_COMPLETED)
    for f in fin:
      m=running.pop(f);r=f.result()
      if r['rc']==0:
        done[m]=r
        for c in rdeps[m]:
          indeg[c]-=1
          if indeg[c]==0:ready.append(c)
      else:fail(m)
      if r['rc']!=0 or r['object']!=r['recordedObject'] or len(done)%100==0:
        log('COMPILE',len(done),m,'rc',r['rc'],r['seconds'],'s','same' if r['object']==r['recordedObject'] else 'OTHER-OBJECT')
same=sum(1 for r in done.values() if r['object']==r['recordedObject'])
pm=sum(1 for r in done.values() if r['parts'] and all(r['parts'].values()))
log('compiled',len(done),'failed',len(failed),'same-object',same,'all-parts-same',pm)

other=sorted(m for m,r in done.items() if r['object']!=r['recordedObject'])
json.dump(dict(compiled=len(done),failed=sorted(failed),sameObject=same,allPartsSame=pm,otherObject=other),open(R/'summary.json','w'),indent=1)
log('END')
