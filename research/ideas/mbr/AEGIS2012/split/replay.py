"""Prepare only the split proof path. No install, network, CI, or build by default."""
from pathlib import Path as P
import argparse,csv,hashlib,json,os,re,resource,shutil,subprocess,sys

HERE=P(__file__).resolve().parent
ROOT='AegisSplitRiemannV1'
GAP='AegisSplitGapV1'

def require(b,msg):
    if not b:raise SystemExit('STOP '+str(msg))

def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def run(argv,env,cwd,log):
    with log.open('x') as f:
        print(*argv,file=f,flush=True)
        p=subprocess.run(argv,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT)
        print('RC='+str(p.returncode),file=f)
    require(not p.returncode,'command failed '+str(log))
    return log.read_text()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--ports',type=P,required=True,help='796 inputs before either density patch')
    ap.add_argument('--out',type=P,required=True,help='new work directory')
    ap.add_argument('--checkout',type=P,help='pinned checkout with built Mathlib')
    ap.add_argument('--external',type=P,help='old cache with 782 unchanged imports')
    ap.add_argument('--overlay',type=P,help='14 revised external objects')
    ap.add_argument('--local',type=P,help='prior local objects, 28 needed')
    ap.add_argument('--extensions',type=P,help='prior 7 objects, 6 needed for the theorem')
    ap.add_argument('--split',type=P,help='new objects, 10 needed for the theorem')
    ap.add_argument('--with-gap',action='store_true',help='include the separate scale comparison')
    ap.add_argument('--execute',action='store_true',help='build groups without a cache and test the consumer')
    a=ap.parse_args()
    require(a.checkout or not any((a.execute,a.external,a.overlay,a.local,a.extensions,a.split)),'--checkout required')
    os.umask(0o077)
    out=a.out.resolve()
    m=HERE.parent.parent
    dense=m/'AEGIS2012/dense'
    core=m/'AEGIS1912'
    pinned={'PINS.json':'a3fc3abd5571465aadb896a90afde3c3a11bfc1f946c984da4b965ba16c57d74',
        'dense/replay.py':'bc214d1128bfdf4b1162970dd6b12b91ea8d8ecd11b078bbfe83450a96fbdb93',
        'dense/SHA256SUMS':'3d5b47c8ca1c5dbb961631e5f9676cc50afea316c5993e963b1ad6ee5a083b04',
        'split/OBJECTS.tsv':'197bb5161f01061571132901b5b47c02f2f328903614075dc38d4d65ff5d1656'}
    for k,h in pinned.items():require(digest((HERE.parent if '/' in k else core)/k)==h,k)
    for r in (dense/'SHA256SUMS').read_text().splitlines():
        h,k=r.split('  ',1)
        require(digest(dense/k)==h,k)
    cmd=[sys.executable,'-I',str(dense/'replay.py'),'--ports',str(a.ports.resolve()),'--out',str(out)]
    if a.checkout:cmd.extend(['--checkout',str(a.checkout.resolve())])
    # Use the parent to reconstruct source overlays and check pins. Its target is never built.
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','GIT_'))}
    env.update(LEAN_NUM_THREADS='1',GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
    subprocess.run(cmd,env=env,check=True)
    env.update(TMPDIR=str(out),GIT_CEILING_DIRECTORIES=str(out))
    src=out/'src'
    obj=out/'obj'
    def relative(n):return P(*n.split('.')).with_suffix('.lean')
    rows={n[:-5].replace('/','.'):('external',s,o) for n,_,s,o in
          csv.reader((core/'PORTS.sha256.tsv').open(),delimiter='\t')}
    for r in csv.DictReader((dense/'OBJECTS.tsv').open(),delimiter='\t'):
        rows[r['module']]=('overlay' if r['group']=='external' else 'local',r['source'],r['object'])
    extras=set()
    for r in csv.DictReader((HERE/'OBJECTS.tsv').open(),delimiter='\t'):
        n=r['module']
        require(n not in rows and re.fullmatch('Aegis[A-Za-z0-9]+',n),n)
        require((m/r['path']).name==relative(n).name,n)
        shutil.copyfile(m/r['path'],src/relative(n))
        rows[n]=('split' if r['group']=='new' else 'extensions',r['source'],r['object'])
        if r['use']=='gap':extras.add(n)
    require(len(rows)==846 and extras=={GAP,'AegisScaleV1'},'manifest size')
    for n,(_,s,_) in rows.items():require(digest(src/relative(n))==s,'source '+n)
    blocked={'AegisSixthRiemannV1','AegisQuadraticRiemannV1','AegisRiemannV1',
             'New.Reduction.MainInequality','New.Reduction.OneSidedBound','Lib.Analytic.Landau'}
    done=set()
    stack=set()
    order=[]
    def visit(n):
        if n in done or n=='Mathlib' or n.startswith('Mathlib.'):return
        require(n not in stack and n in rows and n not in blocked,'invalid import '+n)
        stack.add(n)
        for v in re.findall(r'^import\s+(\S+)',(src/relative(n)).read_text(),re.M):visit(v)
        stack.remove(n)
        done.add(n)
        order.append(n)
    visit(ROOT)
    require(len(done)==840 and not done&extras,'proof dependency count')
    if a.with_gap:
        visit(GAP)
        require(len(done)==842 and extras<=done,'comparison count')
    require(sum(n.startswith('Aegis') for n in order)==len(order)-796,'external count')
    print('ROOT_ONLY 840  COMPARISON',len(done)-840,'  IMPORTS_OF_EARLIER_TERMINALS 0',flush=True)
    # Keep previous terminal and unused files off the search path, including their sources.
    excluded=out/'excluded'
    excluded.mkdir()
    for n in rows.keys()-done:
        require(n.startswith('Aegis'),n)
        (src/relative(n)).rename(excluded/relative(n))
    (out/'order.txt').write_text(''.join(n+'\n' for n in order))
    if not a.checkout:return
    pins=json.loads((core/'PINS.json').read_bytes())
    check=a.checkout.resolve()
    tool=P(subprocess.check_output(['lean','--print-prefix'],cwd=check,env=env,text=True).strip())
    env['PATH']=str(tool/'bin')+os.pathsep+env['PATH']
    libs=[check/'.lake/packages'/p/'.lake/build/lib/lean' for p in pins['search_order']]
    env['LEAN_PATH']=os.pathsep.join(map(str,[obj]+[p for p in libs if p.is_dir()]))
    cached=set()
    for n in order:
        g,_,want=rows[n]
        path=getattr(a,g)
        if not path:continue
        rel=relative(n).with_suffix('.olean')
        loc=(path/rel).resolve(strict=True)
        require(digest(loc)==want,'object '+n)
        dst=obj/rel
        dst.parent.mkdir(exist_ok=True,parents=True)
        dst.symlink_to(loc)
        cached.add(n)
    print('CACHE_VERIFIED',len(cached),'REMAINING',len(order)-len(cached),flush=True)
    if not a.execute:return
    low,high=resource.getrlimit(resource.RLIMIT_STACK)
    if 0<=low<2**28:resource.setrlimit(resource.RLIMIT_STACK,(2**28,high))
    extra=['-DwarningAsError=true']
    flags=pins['dependency_flags']
    for n in order:
        loc=obj/relative(n).with_suffix('.olean')
        if n not in cached:
            loc.parent.mkdir(exist_ok=True,parents=True)
            build=flags+(extra if n.startswith('Aegis') else [])
            run(build+['-o',str(loc),str(relative(n))],env,src,out/(n+'.log'))
            chk=run(['leanchecker','-v',n],env,src,out/(n+'.check.log'))
            require('replaying '+n in chk.splitlines(),'no replay '+n)
            print('COMPILED',n,digest(loc),flush=True)
        require(digest(loc)==rows[n][2],'byte mismatch '+n)
    shutil.copyfile(HERE/'audit/UseSplit.lean.in',src/'UseSplit.lean')
    t=run(flags+extra+['UseSplit.lean'],env,src,out/'UseSplit.log')
    require('type=exact three_earlier_terminals=absent' in t and
            "'AegisOmega.split_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]" in t,'consumer')
    print(t)
if __name__=='__main__':main()
