"""Link only a small driver against the unmodified Lean4Lean inputs in the evidence pack."""
from pathlib import Path as P
import sys,os,csv,hashlib,subprocess,shlex,time
assert not sys.flags.optimize
os.umask(0o077)
HERE=P(__file__).resolve().parent
assert len(sys.argv)==3
base,current=map(lambda s:P(s).resolve(strict=True),sys.argv[1:])
T=P(os.environ['TOOL']);R=P(os.environ['RAM'])/'second'
B=P(os.environ['F'])/'.lake/packages/batteries/.lake/build/lib/lean'
os.environ.update(LEAN_PATH=f"{R}/obj:{B}",TMPDIR=str(R),LEAN_NUM_THREADS="1")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(args):
    print(shlex.join(map(str,args)),flush=True)
    subprocess.run(args,cwd=HERE,check=True)
manifest=HERE/'MODULES.tsv'
if not manifest.exists():manifest=HERE.parent/'second/MODULES.tsv'
assert sha(manifest)=='5100349ff7996631162482f5bcc9a7b2bd9ccaa3e51b1d1de265b0bbe4f3187a'
objects=[]
for r in csv.DictReader(manifest.open(),delimiter='\t'):
    name=r['module']
    f=P(*name.split('.'))
    o=R/'ir'/f.with_suffix('.o')
    ol=(B if name.startswith('Batteries') else R/'obj')/f.with_suffix('.olean')
    assert sha(o)==r['object_sha256'] and sha(ol)==r['olean_sha256'],name
    objects.append(o)
assert len(objects)==27
print('STOCK MODULES',sha(manifest),'matched',len(objects),flush=True)
p=HERE/'CheckDelta.lean'
tag='CheckDelta-'+sha(p)[:16]
c=R/(tag+'.c');exe=R/tag
assert not exe.exists()
print('DRIVER',sha(p))
run([T/'bin/lean','--trust=0','-j1','--tstack=65536','-DwarningAsError=true','-c',c,p.name])
run([T/'bin/leanc','-leanshared','-O3','-DNDEBUG','-Wl,--threads=1','-Wl,-rpath,'+str(T/'lib/lean'),c,*objects,'-lInit_shared','-lleanshared_2','-lleanshared_1','-lleanshared','-o',exe])
print('BINARY',sha(exe),flush=True)
start=time.monotonic()
run([exe,base,current])
print(f"elapsed={time.monotonic()-start:.2f}s",flush=True)
