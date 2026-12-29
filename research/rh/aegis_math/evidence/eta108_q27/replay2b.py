"""Diagnostic continuation of replay2.py in the same WORKDIR: AegisBrauerSeriesV1.lean gets one added
line `import Mathlib.NumberTheory.LSeries.Dirichlet` (no proof change); the modules that failed or were
skipped are compiled; then leanchecker (AEGIS + the 9 new TauCeti modules) and the two Q27 audits.
Usage: replay2b.py BASE_PKG Q27_PKG WORKDIR RECEIPTS JOBS"""
import json,sys,os,re,hashlib,subprocess,time,shutil
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor,FIRST_COMPLETED,wait
B,Q,W,R=map(P,sys.argv[1:5]);JOBS=int(sys.argv[5])
BIN='/root/.elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin'
def fsha(p):
  h=hashlib.sha256()
  with open(p,'rb') as f:
    for c in iter(lambda:f.read(1<<20),b''):h.update(c)
  return h.hexdigest()
def log(*a):
  with open(R/'progress2b.txt','a') as f:print(time.strftime('%H:%M:%S'),*a,file=f,flush=True)
bl=json.load(open(B/'evidence/logs.json'));ql=json.load(open(Q/'evidence/logs.json'));rec={**bl,**ql}
tau,src,out,mobj=W/'tau',W/'src',W/'out',W/'mobj'
def path_of(m):return m.replace('.','/')+'.lean'
def root_of(m):return tau if m.startswith('TauCeti.') else src
PATCH={'AegisBrauerSeriesV1':('import AegisBrauerPrimesV1\n','import AegisBrauerPrimesV1\nimport Mathlib.NumberTheory.LSeries.Dirichlet\n')}
patched={}
for m,(a,b) in PATCH.items():
  f=src/path_of(m);t=f.read_text()
  if fsha(f)==rec[m]['lean']['source']:
    assert t.count(a)==1;f.write_text(t.replace(a,b))
  patched[m]=dict(original=rec[m]['lean']['source'],patched=fsha(f),added=b[len(a):].strip())
log('patched',patched)
pat=re.compile(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)')
deps={m:{i for i in pat.findall((root_of(m)/path_of(m)).read_text()) if i in rec} for m in rec}
done={m for m in rec if (R/'mods'/(m+'.json')).exists() and json.load(open(R/'mods'/(m+'.json')))['rc']==0}
todo=[m for m in rec if m not in done];log('to compile',len(todo))
env=dict(os.environ,LEAN_PATH=f'{out}:{mobj}',LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='15',PATH=BIN+':'+os.environ['PATH'])
def run(argv,cwd,timeout=None):
  t=time.time()
  try:r=subprocess.run(['bash','-c','ulimit -s 524288; exec "$@"','x',*argv],cwd=cwd,env=env,capture_output=True,text=True,timeout=timeout);rc,o=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired:rc,o=-999,'TIMEOUT'
  return rc,o,round(time.time()-t,1)
(R/'mods_repair').mkdir(exist_ok=True)
def comp(m):
  path=path_of(m);x=rec[m]['lean'];flags=x['argv'][1:-3];o=out/(path[:-5]+'.olean');o.parent.mkdir(parents=True,exist_ok=True)
  rc,outp,dt=run([BIN+'/lean',*flags,'-o',str(o),path],root_of(m))
  r=dict(module=m,rc=rc,seconds=dt,flags=flags,source=fsha(root_of(m)/path),recordedSource=x['source'],
    object=fsha(o) if rc==0 and o.exists() else None,recordedObject=x['object'],recordedOutput=rec[m]['compilerOutput'][-1500:],output=outp[-3000:])
  (R/'mods_repair'/(m+'.json')).write_text(json.dumps(r,indent=1));return r
rdeps={m:set() for m in rec}
for m,ds in deps.items():
  for d in ds:rdeps[d].add(m)
indeg={m:len(deps[m]-done) for m in todo};ready=[m for m in todo if indeg[m]==0];failed=set();ok={};running={}
with ThreadPoolExecutor(JOBS) as ex:
  while ready or running:
    while ready and len(running)<JOBS:
      m=ready.pop(0)
      if m not in failed:running[ex.submit(comp,m)]=m
    if not running:break
    fin,_=wait(running,return_when=FIRST_COMPLETED)
    for f in fin:
      m=running.pop(f);r=f.result()
      log('COMPILE',m,'rc',r['rc'],r['seconds'],'s','same' if r['object']==r['recordedObject'] else 'OTHER-OBJECT')
      if r['rc']==0:
        ok[m]=r
        for c in rdeps[m]:
          if c in indeg:
            indeg[c]-=1
            if indeg[c]==0:ready.append(c)
      else:
        st=[m]
        while st:
          y=st.pop()
          if y in failed:continue
          failed.add(y);st+=[c for c in rdeps[y] if c in indeg]
log('repair compiled',len(ok),'failed',sorted(failed))
allok=done|set(ok)
tocheck=[m for m in rec if m in allok and (not m.startswith('TauCeti.') or m in ql)]
def chk(m):
  rc,o,dt=run([BIN+'/leanchecker','-v',m],W,timeout=7200)
  r=dict(module=m,rc=rc,seconds=dt,replayed=('replaying '+m) in o,outputSha=hashlib.sha256(o.encode()).hexdigest(),tail=o[-1500:])
  (R/'checks'/(m+'.json')).write_text(json.dumps(r,indent=1));return r
cres={}
with ThreadPoolExecutor(JOBS) as ex:
  for r in ex.map(chk,tocheck):
    cres[r['module']]=r
    if r['rc']!=0 or not r['replayed']:log('CHECK-FAIL',r['module'],r['rc'],r['tail'][-200:])
log('checked',len(cres),'rc0+replayed',sum(1 for r in cres.values() if r['rc']==0 and r['replayed']))
A=W/'audit';A.mkdir(exist_ok=True)
for f in ['AuditHecke.lean','AuditMerge.lean','pathsX.py','pathsY.py']:shutil.copyfile(Q/f,A/f)
for f in ['AuditArtin.lean','AuditEta.lean','AuditMasks.lean']:shutil.copyfile(B/f,A/f)
def sig(t):return sorted(x.strip() for x in t.split('UNION ')[0].split('CHECKED_TYPE ')[1:])
aud={}
F6=['rootOwner','axioms','constants','sortedNamesSha256','upstreamNewLib','sensitive']
for tag,py in [('AuditHecke','pathsX.py'),('AuditMerge','pathsY.py')]:
  rc,o,dt=run([BIN+'/lean','--trust=0','-j1','--tstack=400000','-DwarningAsError=true','-DautoImplicit=false',tag+'.lean'],A)
  (R/(tag+'.log')).write_text(o);res=dict(rc=rc,seconds=dt,sorryAx='sorryAx' in o)
  if rc==0:
    p=subprocess.run(['python3','-I',py,tag],cwd=A,capture_output=True,text=True);res['pathsRc']=p.returncode
    res['typesSame']=sig(o)==sig((Q/'evidence'/(tag+'.log')).read_text())
    if p.returncode==0:
      exp=json.load(open(Q/'evidence'/(tag+'.json')));seen=json.load(open(A/(tag+'.json')));shutil.copyfile(A/(tag+'.json'),R/(tag+'.json'))
      res['roots']=len(seen);res['rootsSame']=set(seen)==set(exp)
      res['fieldMismatches']=[(k,f,exp[k][f] if f!='axioms' else None,seen[k][f] if f!='axioms' else None) for k in exp for f in F6 if k in seen and exp[k][f]!=seen[k][f]][:30]
      res['jsonIdentical']=fsha(A/(tag+'.json'))==fsha(Q/'evidence'/(tag+'.json'))
    t=A/(tag+'.tsv')
    if t.exists():res['tsvSha']=fsha(t);t.unlink()
  aud[tag]=res;log('AUDIT',tag,{k:v for k,v in res.items() if k!='fieldMismatches'},'mismatches',len(res.get('fieldMismatches',[])))
json.dump(dict(patched=patched,repairCompiled=len(ok),repairFailed=sorted(failed),
  repairOther=sorted(m for m,r in ok.items() if r['object']!=r['recordedObject']),
  checked=len(cres),checkOk=sum(1 for r in cres.values() if r['rc']==0 and r['replayed']),
  checkFail=sorted(m for m,r in cres.items() if r['rc']!=0 or not r['replayed']),audits=aud),open(R/'summary2b.json','w'),indent=1)
log('END2B')
