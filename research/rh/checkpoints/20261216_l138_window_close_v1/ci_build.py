#!/usr/bin/env python3
"""Compile a list of Lean modules with `lean --trust=0` + `leanchecker`, in parallel.

Usage: ci_build.py SRC_DIR OUT_DIR JOBS MODULE_LIST_FILE

Copy of 20261216_l138_centre_ci_v1/ci_build.py; the per-command timeout is read from
CI_BUILD_TIMEOUT (default 3600s, as in the original).

Modules are built in list order, respecting imports between listed modules;
imports outside the list must already be on LEAN_PATH. Fails closed: the
first non-zero exit stops scheduling and the script exits 1.
"""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path

src, out, jobs = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
order = Path(sys.argv[4]).read_text().split()
(out / 'olean').mkdir(parents=True, exist_ok=True)
(out / 'logs').mkdir(parents=True, exist_ok=True)
mods = set(order)
deps = {m: {w for l in (src / f'{m}.lean').read_text().splitlines() if l.startswith('import ')
            for w in l.split()[1:] if w in mods} for m in order}
env = dict(os.environ)
env['LEAN_PATH'] = f"{out / 'olean'}:{env['LEAN_PATH']}"


def run(log, label, cmd):
    with open(log, 'w') as f:
        rc = subprocess.call(['timeout', os.environ.get('CI_BUILD_TIMEOUT', '3600s'), *cmd], stdout=f, stderr=subprocess.STDOUT, env=env)
        f.write(f'{label} exit={rc}\n')
    return rc


def build(m):
    rc = run(out / 'logs' / f'{m}.lean.log', 'lean --trust=0',
             ['lean', '--threads=1', '--tstack=65536', '--trust=0', '-R', str(src),
              '-o', str(out / 'olean' / f'{m}.olean'), str(src / f'{m}.lean')])
    if rc:
        return m, f'lean rc={rc}'
    rc = run(out / 'logs' / f'{m}.leanchecker.log', 'leanchecker', ['leanchecker', m])
    return m, (f'leanchecker rc={rc}' if rc else 'ok')


done, running, failed = set(), {}, []
with ThreadPoolExecutor(jobs) as pool:
    while len(done) < len(order) and not failed:
        for m in order:
            if len(running) >= jobs:
                break
            if m not in done and m not in running and deps[m] <= done:
                running[m] = pool.submit(build, m)
        if not running:
            failed.append('UNSCHEDULABLE')
            break
        fin, _ = wait(running.values(), return_when=FIRST_COMPLETED)
        for f in fin:
            m, st = f.result()
            del running[m]
            print(f'{st} {m} [{len(done) + 1}/{len(order)}]', flush=True)
            (done.add(m) if st == 'ok' else failed.append(m))
    for f in running.values():
        f.result()
if failed:
    for m in failed:
        log = out / 'logs' / f'{m}.lean.log'
        if log.exists():
            print(log.read_text()[-4000:])
    print('FAILED ' + ' '.join(failed), flush=True)
    sys.exit(1)
print('ALL OK', flush=True)
