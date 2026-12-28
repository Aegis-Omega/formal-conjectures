#!/usr/bin/env python3
"""Driver for the AEGIS-Moving-2812 kernel replay. Mirrors that package's replay.py --out.
Two differences, both forced by this host: (1) modules compile in dependency order with
--jobs workers instead of one at a time; (2) the host exposes cgroup v1 only, so the
cgroup-v2 requirement is not applied and the fresh leanchecker run is guarded by a /proc
VmRSS watcher instead of bind/fresh.py. Same pinned checker and library hashes, same command,
same environment and the same input seal before and after.
Run under `lake env` from a project whose lean-toolchain and lake-manifest.json equal the package's."""
from pathlib import Path as P
import argparse, hashlib, json, os, resource, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

def require(x, why):
    if not x: raise SystemExit('STOP ' + str(why))
def data(p): return json.loads(P(p).read_text())
def sha(p):
    with open(p, 'rb') as f: return hashlib.file_digest(f, 'sha256').hexdigest()
def stamp(): return time.strftime('%H:%M:%S', time.gmtime())
def run(c, wd, log, check=True):
    print(stamp(), ' '.join(map(str, c)), flush=True)
    log = P(log); log.parent.mkdir(parents=True, exist_ok=True)
    with log.open('wb') as out:
        p = subprocess.run(c, cwd=wd, stdout=out, stderr=subprocess.STDOUT)
    log.with_suffix('.rc').write_text(str(p.returncode) + '\n')
    if p.returncode and check:
        print(log.read_text(errors='replace')[-2600:]); raise SystemExit(p.returncode)
    return p.returncode
def flags(m):
    f = ['lean', '--trust=0', '-j1', '--tstack=400000', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']
    if not m.startswith('OAI.'): f += ['-DwarningAsError=true']
    return f
def inputs(D, R):
    sysroot = P(subprocess.check_output(['lean', '--print-prefix'], text=True).strip()).resolve()
    for f, h in data(R/'context/compiler.json')['files'].items(): require(sha(sysroot/f) == h, f + ' mismatch')
    pwd = P.cwd()
    for f in ['lean-toolchain', 'lake-manifest.json']:
        require((pwd/f).is_file() and sha(pwd/f) == sha(D/f), 'run in project with exact ' + f)
    paths = [P(d).resolve() for d in os.environ['LEAN_PATH'].split(':') if d]
    packages = (pwd/'.lake/packages').resolve()
    paths = [d for d in paths if d.is_relative_to(packages) or d.is_relative_to(sysroot)]
    paths.append(sysroot/'lib/lean')
    used = data(R/'mathlib-used.json')
    for n, h in used.items():
        z = n.replace('.', '/') + '.olean'
        p = next((v/z for v in paths if (v/z).is_file()), None)
        require(p and sha(p) == h, 'external import ' + n)
    os.environ.update(LEAN_SYSROOT=str(sysroot), TOOL=str(sysroot), PATH=str(sysroot/'bin') + ':' + os.environ['PATH'],
                      LEAN_NUM_THREADS='1', MIMALLOC_PURGE_DELAY='0')
    for cmd in ['git', 'gcc', 'zstd', 'sha256sum', 'stdbuf', 'bash', 'python3']: require(shutil.which(cmd), cmd)
    print(stamp(), 'Pinned compiler and', len(used), 'direct external object fingerprints OK', flush=True)
    return paths

def main():
    a = argparse.ArgumentParser()
    a.add_argument('--pkg', type=P, required=True); a.add_argument('--base', type=P, required=True)
    a.add_argument('--out', type=P, required=True); a.add_argument('--jobs', type=int, default=3)
    a.add_argument('--cap-gib', type=float, default=13.0)
    a.add_argument('--resume', action='store_true')
    o = a.parse_args()
    D = o.pkg.resolve(); R = D/'receipt'; b = o.base.resolve()
    rows = data(R/'build.json'); record = data(R/'commands.json'); old = data(b/'receipt/commands.json')
    used = set()
    for row in rows:
        k = row['module']; check = row['base']
        require(k not in used and set(row['imports']) <= used, k)
        s = (b if check else D)/'src'/(k.replace('.', '/') + '.lean')
        require(sha(s) == row['sha256'], str(s))
        cmd = (old if check else record)[k]['command']
        if cmd: require(' '.join(flags(k)) in cmd, k + ' flags')
        used.add(k)
    print(stamp(), 'plan: DAG and', len(rows), 'source hashes match', flush=True)
    subprocess.run([sys.executable, '-I', str(D/'verify.py'), '--base', str(b)], check=True)
    paths = inputs(D, R)
    w = o.out.resolve()
    src = w/'src'; out = w/'out34'; lg = w/'logs34'; cone = w/'movingCone'; prefix = cone/'base'
    if o.resume:
        require(all(d.is_dir() for d in [src, out, lg, cone, prefix, w/'tmp', w/'movingBind', w/'movingControls']), 'resume needs the earlier work directory')
        require(not (cone/'closed').exists() and not (w/'bind').exists(), 'resume only before the bind step')
    else:
        require(not w.exists() and not any(w.is_relative_to(t) for t in (D, b)) and ':' not in str(w), 'fresh work directory')
        w.mkdir(parents=True)
        for d in [src, out, lg, cone, prefix, w/'tmp']: d.mkdir()
        for name, sub in [('movingBind', 'bind'), ('movingControls', 'controls')]:
            shutil.copytree(D/sub, w/name, ignore=shutil.ignore_patterns('*.log', '*.rc'))
    os.environ.update(LEAN_PATH=':'.join(map(str, [out] + paths)), TMPDIR=str(w/'tmp'))
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    require(hard < 0 or hard >= 512*2**20, 'increase stack limit')
    resource.setrlimit(resource.RLIMIT_STACK, (512*2**20, hard))
    for r in rows:
        rel = r['module'].replace('.', '/')
        (out/rel).parent.mkdir(parents=True, exist_ok=True); (src/rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile((b if r['base'] else D)/'src'/(rel + '.lean'), src/(rel + '.lean'))
    def job(r):
        k = r['module']; rel = k.replace('.', '/'); t0 = time.monotonic()
        rc = run(flags(k) + ['-o', '../out34/' + rel + '.olean', rel + '.lean'], src, lg/(k + '.log'), check=False)
        return k, rc, round(time.monotonic() - t0, 1)
    done, started, failed, secs, running = set(), set(), [], {}, {}
    if o.resume:
        for r in rows:
            k = r['module']; rc = lg/(k + '.rc'); obj = out/(k.replace('.', '/') + '.olean')
            if rc.is_file() and rc.read_text().strip() == '0' and obj.is_file() and sha(obj) == r['olean']:
                done.add(k); started.add(k)
        print(stamp(), 'resume: kept', len(done), 'modules compiled earlier here with RC 0 and the recorded object', flush=True)
    with ThreadPoolExecutor(o.jobs) as ex:
        while True:
            if not failed:
                for r in rows:
                    if len(running) >= o.jobs: break
                    if r['module'] not in started and set(r['imports']) <= done:
                        started.add(r['module']); running[ex.submit(job, r)] = r['module']
            if not running: break
            fin, _ = wait(list(running), return_when=FIRST_COMPLETED)
            for f in fin:
                k, rc, dt = f.result(); del running[f]; secs[k] = dt
                (failed.append(k) if rc else done.add(k))
            print(stamp(), f'compiled {len(done)}/{len(rows)} running {len(running)} failed {failed}', flush=True)
    (w/'compile-seconds.json').write_text(json.dumps(secs, indent=0) + '\n')
    if failed:
        for k in failed: print('FAILED', k); print((lg/(k + '.log')).read_text(errors='replace')[-2600:])
        raise SystemExit(1)
    diffs = []
    with (w/'objects.tsv').open('w') as f:
        for r in rows:
            h = sha(out/(r['module'].replace('.', '/') + '.olean')); print(r['module'], h, r['olean'], sep='\t', file=f)
            if h != r['olean']: diffs.append(r['module'])
    print(stamp(), 'objects different from build.json:', len(diffs), diffs[:20], flush=True)
    for k, item in record.items():
        if item['leanchecker_rc'] is not None: run(['leanchecker', '-v', k], w, lg/(k + '.check.log'))
    shutil.copytree(b/'bind', w/'bind')
    run(['bash', 'cc.sh'], w/'bind', lg/'cc-base.log')
    run([w/'bind/BindInert', 'reference'], prefix, lg/'spec-base.log')
    run([w/'bind/BindInert', 'export'], prefix, lg/'bind-base.log')
    run(['bash', 'cc.sh'], w/'movingBind', lg/'cc-joint.log')
    run([w/'movingBind/BindMoving', 'reference'], cone, lg/'spec.log')
    run([w/'movingBind/BindMoving', 'export'], cone, lg/'export.log')
    t = (lg/'export.log').read_text()
    for v in ['STATEMENT_EQUAL 60341 mismatch=0', 'RELATIVE_BEFORE_RH true', 'PREFIX_TERMS_EQUAL 124087 parts=84 mismatch=0',
              'REBIND AegisOmega.Moving.joint 136765 external_imports=0 parts=93 deltas=0']:
        require(v in t, v)
    closed = cone/'closed'; closed.mkdir()
    with (cone/'BOUND.sha256').open('w') as f:
        for z in sorted([*prefix.glob('Inert*.olean.zst'), *cone.glob('Moving*.olean.zst')], key=lambda v: v.name):
            p = closed/z.stem; subprocess.run(['zstd', '-qd', z, '-o', p], check=True)
            print(sha(p) + '  closed/' + p.name, file=f)
    require(len(list(closed.glob('*.olean'))) == 93, 'incomplete')
    tool = os.environ['TOOL']; exe = tool + '/bin/leanchecker'
    require(sha(exe) == 'ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe', 'wrong checker')
    require(sha(tool + '/lib/lean/libleanshared.so') == '6b30cc963d065fc9d2f87f7e9cbe0682b23000ae5425bccd769c5d477fa74f13', 'wrong library')
    def seal():
        m = cone/'BOUND.sha256'; items = m.read_text().splitlines()
        require(len(items) == len(list(closed.glob('*.olean'))) > 1, 'size')
        for row in items:
            hd, n = row.split(); require(sha(cone/n) == hd, n)
        return sha(m)
    s0 = seal()
    cmd = ['stdbuf', '-oL', '-eL', exe, '-v', '--fresh', 'MovingRoot']
    env = {'PATH': tool + '/bin:/usr/bin:/bin', 'LEAN_NUM_THREADS': '1', 'LEAN_PATH': str(closed),
           'MIMALLOC_PURGE_DELAY': '0', 'TMPDIR': str(cone), 'LC_ALL': 'C.UTF-8'}
    cap = int(o.cap_gib * 2**30); peak = 0; why = None; t0 = time.monotonic()
    print(stamp(), ' '.join(cmd), flush=True)
    with open(cone/'fresh.log', 'xb', buffering=0) as log:
        child = subprocess.Popen(cmd, cwd=cone, stdout=log, stderr=subprocess.STDOUT, env=env)
        while child.poll() is None:
            try:
                rss = [int(l.split()[1]) for l in open(f'/proc/{child.pid}/status') if l.startswith('VmRSS:')]
            except (FileNotFoundError, ProcessLookupError): break
            if rss: peak = max(peak, rss[0]*1024)
            if peak >= cap: why = 'rss_cap'; child.terminate(); break
            time.sleep(0.5)
        rc = child.wait()
    s1 = seal()
    res = dict(term='AegisOmega.Moving.joint', cmd=cmd, env=env, exe_sha=sha(exe), input_sha=s0, input_after=s1, rc=rc,
               stop=why, elapsed_s=round(time.monotonic() - t0, 3), peak_rss_observed_bytes=peak,
               guard=f'/proc VmRSS watcher, cap {o.cap_gib} GiB; host exposes cgroup v1 only')
    (cone/'fresh.json').write_text(json.dumps(res, indent=2) + '\n')
    print(stamp(), {k: res[k] for k in ['rc', 'stop', 'elapsed_s', 'peak_rss_observed_bytes']}, flush=True)
    require(s1 == s0, 'input changed'); require(rc == 0, f'fresh rc {rc}')
    run(['bash', 'run.sh'], w/'movingControls', lg/'negative.log')
    print(stamp(), 'Rechecked. Object hash differences from original (if any):', diffs, flush=True)
if __name__ == '__main__': main()
