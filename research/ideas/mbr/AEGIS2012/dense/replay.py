"""Build isolated seven-sixths sources and optionally check a cache or compile.
The default mode applies two patches to copies and checks the full import graph.
"""
import argparse, csv, hashlib, json, os, re, resource, shutil, subprocess
from pathlib import Path as P

HERE=P(__file__).resolve().parent
def require(b,message):
    if not b: raise SystemExit('STOP '+str(message))
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def output(args,env,cwd):
    return subprocess.check_output(args,env=env,cwd=cwd,text=True).strip()
def checked(args,env,work,name):
    p=work/(name+'.log')
    print(*args,flush=True)
    with p.open('x') as f:
        print(*args,file=f,flush=True)
        res=subprocess.run(args,cwd=work,env=env,stdout=f,stderr=subprocess.STDOUT)
        print('RC='+str(res.returncode),file=f)
    if res.returncode:raise SystemExit('failure in '+str(p))
    return p.read_text()
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--checkout',type=P,help='pinned formal-conjectures checkout')
    a.add_argument('--mbr',type=P,default=HERE.parent.parent,help='original mbr directory from parent')
    a.add_argument('--ports',type=P,required=True,help='796 adapted .lean files before PORT.patch')
    a.add_argument('--out',type=P,required=True,help='a new directory outside the checkout')
    a.add_argument('--external',type=P,help='old 796-object tree, of which 782 are used')
    a.add_argument('--overlay',type=P,help='14 new external objects')
    a.add_argument('--local',type=P,help='32 matching Aegis objects')
    a.add_argument('--execute',action='store_true',help='compile missing groups and test consumer')
    x=a.parse_args()
    require(not x.local or (x.external and x.overlay),'local cache requires matching external caches')
    require(not x.overlay or x.external,'overlay requires external cache')
    require(x.checkout or not(x.execute or x.external),'give --checkout to use Lean or cache')
    src=x.mbr.resolve(strict=True)
    h=src/'AEGIS1912'
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','GIT_'))}
    os.umask(0o077)
    work=x.out.resolve()
    work.mkdir(parents=True,exist_ok=False)
    env.update(LEAN_NUM_THREADS='1',GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0',
               GIT_CEILING_DIRECTORIES=str(work),TMPDIR=str(work))
    code=work/'src'
    code.mkdir()
    pins=json.loads((h/'PINS.json').read_text())
    ports=h/'PORTS.sha256.tsv'
    require(sha(ports)=='928f324ea5addd6d8d0c8ec0bedf26345dac5e8539cd3d5823f429463c13b6ac','port manifest')
    def module_path(m):return P(*m.split('.')).with_suffix('.lean')
    def put(source,p,expected):
        require(sha(source)==expected,'source mismatch '+str(source))
        p.parent.mkdir(parents=True,exist_ok=True)
        require(not p.exists(),'duplicate '+str(p))
        shutil.copyfile(source,p)
    inputs={}
    objects={}
    for n,_,s,o in csv.reader(ports.open(),delimiter='\t'):
        m=n[:-5].replace('/','.')
        require(module_path(m)==P(n) and m not in inputs,n)
        put(x.ports/n,code/n,s)
        inputs[m]=s
        objects[m]=o
    require(len(inputs)==796,'missing ports')
    entries=list(csv.DictReader((HERE/'OBJECTS.tsv').open(),delimiter='\t'))
    previous={r['module']:r for r in csv.DictReader((src/'AEGIS2012/OBJECTS.tsv').open(),delimiter='\t')}
    groups={r['module']:r['group'] for r in entries}
    require(len(groups)==len(entries)==46,'invalid ledger')
    for r in entries:
        m=r['module']
        if r['group']=='external':
            require((inputs[m],objects[m])==(r['base_source'],r['base_object']),m)
        else:
            require(re.fullmatch(r'Aegis[A-Za-z0-9]+',m),m)
            if m in previous:
                require(previous[m]['source_sha256']==r['base_source'] and
                        previous[m]['object_sha256']==r['base_object'],m)
                put(src/module_path(m),code/module_path(m),r['base_source'])
            else:
                require(r['base_source']==r['base_object']=='-',m)
                put(HERE/'proof'/module_path(m),code/module_path(m),r['source'])
        inputs[m]=r['source']
        objects[m]=r['object']
    for fn in ['PORT.patch','LOCAL.patch']:
        output(['git','apply','--no-index','--unidiff-zero','--whitespace=error',str(HERE/fn)],env,code)
    require({p.relative_to(code) for p in code.rglob('*') if p.is_file()}=={module_path(m) for m in inputs},'extra sources')
    for m,s in inputs.items():require(sha(code/module_path(m))==s,m)
    order=[]
    reached=set()
    active=set()
    def visit(m):
        if m in reached or m=='Mathlib' or m.startswith('Mathlib.'):return
        require(m in inputs and m not in active,'bad dependency '+m)
        active.add(m)
        for dep in re.findall(r'^import\s+(\S+)',(code/module_path(m)).read_text(),re.M):visit(dep)
        order.append(m)
        reached.add(m)
        active.remove(m)
    visit('AegisSixthRiemannV1')
    require(len(order)==825 and all(groups.get(k)!='supplement' for k in order),'root dependencies')
    visit('AegisSubpowerV1')
    require(len(order)==828 and reached==set(inputs),'supplement dependencies')
    print('SOURCES_OK 796 + 29 + 3   ROOT AegisOmega.seven_sixths_riemannHypothesis')
    if not x.checkout:return
    base=x.checkout.resolve(strict=True)
    for fn in ['lean-toolchain','lake-manifest.json']:
        require(sha(base/fn)==pins[fn],fn)
    require(output(['lean','--version'],env,base)==pins['lean'],'Lean version')
    tool=P(output(['lean','--print-prefix'],env,base))
    for prog,want in pins['bin_sha256'].items():
        q=tool/'bin'/prog
        require(sha(q)==want,prog)
    env['PATH']=str(tool/'bin')+os.pathsep+env['PATH']
    libs=[]
    for pkg in pins['search_order']:
        path=base/'.lake/packages'/pkg
        require(output(['git','rev-parse','HEAD'],env,path)==pins['packages'][pkg],pkg)
        lib=path/'.lake/build/lib/lean'
        if lib.is_dir():libs.append(str(lib))
    require(sha(base/'.lake/packages/mathlib'/pins['target']['file'])==pins['target']['sha256'],'target')
    for name,expected in pins['shared_sha256'].items():require(sha(tool/'lib/lean'/name)==expected,name)
    print('PINS_OK',pins['lean'],pins['packages']['mathlib'])
    dest=work/'obj'
    dest.mkdir()
    env['LEAN_PATH']=os.pathsep.join([str(dest)]+libs)
    def pool(m):
        if m.startswith('Aegis'):return x.local
        return x.overlay if m in groups else x.external
    count=0
    for m in order:
        p=pool(m)
        if p:
            rel=module_path(m).with_suffix('.olean')
            source=(p/rel).resolve(strict=True)
            require(sha(source)==objects[m],m+'.olean')
            (dest/rel).parent.mkdir(exist_ok=True,parents=True)
            (dest/rel).symlink_to(source)
            count+=1
    print('VERIFIED_CACHE_DIGESTS',count,'NOT_REPLAYED',count,flush=True)
    if not x.execute:return
    low,high=resource.getrlimit(resource.RLIMIT_STACK)
    if 0<=low<2**28:resource.setrlimit(resource.RLIMIT_STACK,(2**28,high))
    flags=pins['dependency_flags']
    for m in order:
        if pool(m):continue
        target=dest/module_path(m).with_suffix('.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        cmd=flags+(['-DwarningAsError=true'] if m.startswith('Aegis') else [])
        checked(cmd+['-o',str(target),str(module_path(m))],env,code,m)
        check=checked(['leanchecker','-v',m],env,code,m+'.check')
        require('replaying '+m in check,'no replay '+m)
        print('OUTPUT',m,sha(target),'byte_match',sha(target)==objects[m],flush=True)
    shutil.copyfile(HERE/'audit/UseSixth.lean.in',code/'UseSixth.lean')
    log=checked(flags+['-DwarningAsError=true','UseSixth.lean'],env,code,'UseSixth')
    require('type=exact both_earlier_terminals=absent' in log and
        "'AegisOmega.seven_sixths_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,'binding')
    print(log)
if __name__=='__main__':main()
