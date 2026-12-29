"""Faithful local replay of the AEGIS-Bagua-Eta108 4.37 base and the Q27 delta.
Usage: replay2.py BASE_PKG Q27_PKG LAKE_PROJECT WORKDIR RECEIPTS JOBS [--check-tau]
Mathlib & deps: lake-built objects from LAKE_PROJECT, checked against the base's evidence/objhashes.
TauCeti, AEGIS base, Q27: compiled with plain lean and the recorded argv flags."""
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
CHECK_SKIP={'TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified'}
tocheck=[m for m in rec if m in done and (not m.startswith('TauCeti.') or m in ql or (CHECK_TAU and m not in CHECK_SKIP))]
def chk(m):
  rc,o,dt=run([BIN+'leanchecker','-v',m],W,timeout=7200)
  r=dict(module=m,rc=rc,seconds=dt,replayed=('replaying '+m) in o,outputSha=hashlib.sha256(o.encode()).hexdigest(),tail=o[-1500:])
  (R/'checks'/(m+'.json')).write_text(json.dumps(r,indent=1));return r
cres={}
with ThreadPoolExecutor(JOBS) as ex:
  for r in ex.map(chk,tocheck):
    cres[r['module']]=r
    if r['rc']!=0 or not r['replayed']:log('CHECK-FAIL',r['module'],r['rc'])
log('checked',len(cres),'rc0+replayed',sum(1 for r in cres.values() if r['rc']==0 and r['replayed']))
A=W/'audit';A.mkdir(exist_ok=True)
for f in ['AuditHecke.lean','AuditMerge.lean','pathsX.py','pathsY.py']:shutil.copyfile(Q/f,A/f)
for f in ['AuditArtin.lean','AuditEta.lean','AuditMasks.lean']:shutil.copyfile(B/f,A/f)
def sig(t):return sorted(x.strip() for x in t.split('UNION ')[0].split('CHECKED_TYPE ')[1:])
aud={}
for tag,py in [('AuditHecke','pathsX.py'),('AuditMerge','pathsY.py')]:
  rc,o,dt=run([BIN+'lean','--trust=0','-j1','--tstack=400000','-DwarningAsError=true','-DautoImplicit=false',tag+'.lean'],A)
  (A/(tag+'.log')).write_text(o);shutil.copyfile(A/(tag+'.log'),R/(tag+'.log'))
  res=dict(rc=rc,seconds=dt)
  if rc==0:
    p=subprocess.run(['python3','-I',py,tag],cwd=A,capture_output=True,text=True);res['pathsRc']=p.returncode
    t=A/(tag+'.tsv');res['tsvSha']=fsha(t) if t.exists() else None
    res['typesSame']=sig(o)==sig((Q/'evidence'/(tag+'.log')).read_text())
    if p.returncode==0:
      exp=json.load(open(Q/'evidence'/(tag+'.json')));seen=json.load(open(A/(tag+'.json')))
      shutil.copyfile(A/(tag+'.json'),R/(tag+'.json'))
      fields=['rootOwner','axioms','constants','sortedNamesSha256','upstreamNewLib','sensitive']
      res['roots']=len(seen);res['rootsSame']=set(seen)==set(exp)
      res['fieldMismatches']=[(k,f) for k in exp for f in fields if k in seen and exp[k][f]!=seen[k][f]][:20]
      res['jsonIdentical']=fsha(A/(tag+'.json'))==fsha(Q/'evidence'/(tag+'.json'))
  aud[tag]=res;log('AUDIT',tag,res)
json.dump(dict(compiled=len(done),failed=sorted(failed),sameObject=same,allPartsSame=pm,
  otherObject=sorted(m for m,r in done.items() if r['object']!=r['recordedObject']),
  checked=len(cres),checkOk=sum(1 for r in cres.values() if r['rc']==0 and r['replayed']),
  checkFail=sorted(m for m,r in cres.items() if r['rc']!=0 or not r['replayed']),audits=aud),open(R/'summary.json','w'),indent=1)
log('END')
