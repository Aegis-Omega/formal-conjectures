"""Rebuild just the quadratic proof, or consume the matching checked objects.
Local operations only. The downloaded objects are a cache, not a fresh kernel check.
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
    a.add_argument('--checkout',type=P,default=HERE.parents[3])
    a.add_argument('--external',type=P,required=True,help='verified 796-object directory')
    a.add_argument('--core',type=P,required=True,help='directory with the five old Aegis*.olean')
    a.add_argument('--cache',type=P,help='read the 20 already checked objects from here')
    a.add_argument('--out',type=P,help='new working directory')
    a.add_argument('--execute',action='store_true',help='run after checking all pins')
    x=a.parse_args()
    src=HERE.parent
    h=src/'AEGIS1912'
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','GIT_'))}
    env.update(LEAN_NUM_THREADS='1',GIT_NO_LAZY_FETCH='1',GIT_OPTIONAL_LOCKS='0')
    os.umask(0o077)
    base=x.checkout.resolve(strict=True)
    ext=x.external.resolve(strict=True)
    pins=json.loads((h/'PINS.json').read_text())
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
    ports=h/'PORTS.sha256.tsv'
    require(sha(ports)=='928f324ea5addd6d8d0c8ec0bedf26345dac5e8539cd3d5823f429463c13b6ac','port manifest')
    expected={P(n).with_suffix('.olean'):s for n,_,_,s in csv.reader(ports.open(),delimiter='\t')}
    require(len(expected)==796 and {p.relative_to(ext) for p in ext.rglob('*') if p.is_file()}==expected.keys(),'external set')
    for n,s in expected.items():require(sha(ext/n)==s,n)
    entries=list(csv.DictReader((HERE/'OBJECTS.tsv').open(),delimiter='\t'))
    require(len(entries)==25 and [r['module'] for r in entries[:5]]==pins['proof'][:5] and
        entries[-1]['module']=='AegisQuadraticRiemannV1','object table')
    for r in entries:
        n=r['module']
        require(re.fullmatch(r'Aegis[A-Za-z0-9]+',n),'unexpected file')
        require(sha(src/(n+'.lean'))==r['source_sha256'],n)
        pool=x.core if r['group']=='core' else x.cache
        if pool is not None: require(sha(pool/(n+'.olean'))==r['object_sha256'],n+'.olean')
    print('PINS_OK',pins['lean'],pins['packages']['mathlib'])
    print('EXTERNAL_OK',len(expected),'SOURCES_OK',len(entries),'OBJECTS_OK',25 if x.cache else 5)
    if not x.execute:return
    require(x.out,'--out is required')
    work=x.out.resolve()
    work.mkdir(parents=True,exist_ok=False)
    low,high=resource.getrlimit(resource.RLIMIT_STACK)
    if 0<=low<2**28:resource.setrlimit(resource.RLIMIT_STACK,(2**28,high))
    env['LEAN_PATH']=os.pathsep.join([str(work),str(ext)]+libs)
    env['TMPDIR']=str(work)
    for r in entries:
        n=r['module'];obj=n+'.olean';f=n+'.lean'
        pool=x.core if r['group']=='core' else x.cache
        if pool is not None:
            shutil.copyfile(pool/obj,work/obj)
            require(sha(work/obj)==r['object_sha256'],obj)
            continue
        shutil.copyfile(src/f,work/f)
        flags=pins['dependency_flags']+['-DwarningAsError=true']
        log=checked(flags+['-o',n+'.next.olean',f],env,work,n)
        (work/(n+'.next.olean')).rename(work/obj)
        check=checked(['leanchecker','-v',n],env,work,n+'.check')
        require('replaying '+n in check,'no replay '+n)
        print('OUTPUT',n,sha(work/obj),'identical',sha(work/obj)==r['object_sha256'])
    shutil.copyfile(HERE/'audit/UseQuadratic.lean.in',work/'UseQuadratic.lean')
    log=checked(pins['proof_flags']+['UseQuadratic.lean'],env,work,'UseQuadratic')
    require('type=exact base_terminal=absent' in log and
        "'AegisOmega.quadratic_riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,'binding')
    print(log)
if __name__=='__main__':main()
