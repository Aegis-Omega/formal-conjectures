"""Local guard for an isolated fresh replay of the AEGIS joint proof closure. Only watch and stop our own child when a resource bound is hit."""
import os,sys,subprocess,time,resource,json,hashlib,shutil,csv
from pathlib import Path as P
def check(v,msg):
    if not v: raise SystemExit('STOP '+msg)
def sha(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def inputs():
    m=P('BOUND.sha256')
    items=m.read_text().splitlines()
    check(len(items)==len(list(P('closed').glob('*.olean')))>1,'size')
    check(sorted(k.split()[1] for k in items)==sorted(map(str,P('closed').glob('*.olean'))),'domain')
    for row in m.read_text().splitlines():
        hd,n=row.split();check(sha(n)==hd,n)
    return sha(m)
seal=inputs()
cg=P('/sys/fs/cgroup')
# Patch: cgroup v1 (hybrid) hosts expose the memory controller under memory/ instead of memory.events.
v1=not (cg/'memory.events').is_file() and (cg/'memory/memory.stat').is_file()
def v1read(n):
    return (cg/'memory'/n).read_text()
def stat():
    if v1:
        s={k:int(v) for k,v in (l.split() for l in v1read('memory.stat').splitlines())}
        k=cg/'memory/memory.kmem.usage_in_bytes'
        return {'anon':s['total_rss'],'shmem':s['total_shmem'],'kernel':int(k.read_text()) if k.is_file() else 0,
                'active_file':s['total_active_file'],'inactive_file':s['total_inactive_file']}
    return {k:int(v) for k,v in (s.split() for s in (cg/'memory.stat').read_text().splitlines())}
def ev():
    if v1:
        o=dict(l.split() for l in v1read('memory.oom_control').splitlines())
        return {'cgroup':'v1','failcnt':v1read('memory.failcnt').strip(),'oom_kill':o.get('oom_kill','?'),'under_oom':o['under_oom']}
    return dict(l.split() for l in (cg/'memory.events').read_text().splitlines())
def current():
    return int(v1read('memory.usage_in_bytes') if v1 else (cg/'memory.current').read_text())
mem=(v1read('memory.limit_in_bytes') if v1 else (cg/'memory.max').read_text()).strip()
if v1 and int(mem)>=2**62:mem='max'
# Patch: never budget above physical RAM when the cgroup itself is unlimited.
ram=int(next(l for l in P('/proc/meminfo').read_text().splitlines() if l.startswith('MemTotal:')).split()[1])*1024
cap=min(int(mem) if mem!='max' else 2**36,17179869184,ram) - 900*1024**2
resource.setrlimit(resource.RLIMIT_CORE,(0,0))
soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
check(hard==resource.RLIM_INFINITY or hard>=512*1024**2,'stack hard limit')
resource.setrlimit(resource.RLIMIT_STACK,(512*1024**2,hard))
tool=os.environ['TOOL']
prefix,=sys.argv[1:]
exe=tool+'/bin/leanchecker'
check(sha(exe)=="ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe","wrong checker")
check(sha(tool+'/lib/lean/libleanshared.so')=='6b30cc963d065fc9d2f87f7e9cbe0682b23000ae5425bccd769c5d477fa74f13','wrong library')
cmd=['stdbuf','-oL','-eL',exe,'-v','--fresh','MovingRoot']
env={'PATH':tool+'/bin:/usr/bin:/bin','LEAN_NUM_THREADS':'1','LEAN_PATH':os.getcwd()+'/closed','MIMALLOC_PURGE_DELAY':'0','TMPDIR':os.getcwd(),'LC_ALL':'C.UTF-8'}
config=dict(sha256_liblean=sha(tool+'/lib/lean/libleanshared.so'),term="AegisOmega.Moving.joint",closure_nodes=136765,cmd=cmd,exe_sha=sha(exe),time_utc=time.strftime('%FT%TZ',time.gmtime()),env=env,before=ev(),cap_bytes=cap,input_sha=seal)
P(prefix+'.json').write_text(json.dumps(config,indent=2)+'\n')
start=time.monotonic();m=0;last=-1;peak=0;why=None
with open(prefix+'.log','xb',buffering=0) as log,open(prefix+'.tsv','x') as mon:
    print('time_s','rss_kib','anon_kib','file_kib','cg_anon_kernel_shmem_kib',sep='\t',file=mon)
    child=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT,env=env)
    while child.poll() is None:
        try:
            s={k:int(v.split()[0]) for k,v in (l.split(':') for l in P(f'/proc/{child.pid}/status').read_text().splitlines() if l.startswith(('RssAnon:','RssFile:','VmRSS:')))}
        except (ProcessLookupError, FileNotFoundError):break
        t=time.monotonic()-start
        if not len(s):continue
        v=stat();risk=v['anon']+v['shmem']+v['kernel'];peak=max(peak,risk)
        m=max(m,s.get('RssAnon',0))
        if t-last>=5.0 or risk>=cap:
            print('%.3f'%t,s.get('VmRSS',0),s.get('RssAnon',0),s.get('RssFile',0),risk//1024,sep='\t',file=mon,flush=True);last=t
        if risk>=cap or current()-(v['active_file']+v['inactive_file'])>=cap:
            why='local_nonreclaimable_budget';child.terminate();break
        time.sleep(.15)
    rc=child.wait()
u=resource.getrusage(resource.RUSAGE_CHILDREN)
config.update(input_after=inputs(),elapsed_s=round(time.monotonic()-start,3),user_s=u.ru_utime,system_s=u.ru_stime,peak_rss_kib=u.ru_maxrss,peak_anon_observed_kib=m,peak_risk_bytes=peak,stop=why,rc=rc,after=ev(),log_sha=sha(prefix+'.log'))
P(prefix+'.json').write_text(json.dumps(config,indent=2)+'\n')
print({k:config[k] for k in ['rc','stop','elapsed_s','peak_rss_kib','peak_anon_observed_kib','after']})
check(config['input_after']==seal,'input changed')
sys.exit(rc if rc>=0 else 128-rc)
