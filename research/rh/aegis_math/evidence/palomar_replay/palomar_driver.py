#!/usr/bin/env python3
"""PALOMAR-REPLAY-01 driver.

Runs the five jobs of the Palomar REPLAY package's replay.py with its own checks (check_tools,
the export hashes and expect()). One change: the three Comparator jobs run without replay.py's
outer bubblewrap layer, because this host refuses the nested proc mount that Comparator's own
bubblewrap sandbox needs inside it ("bwrap: Can't mount proc on /newroot/proc: Operation not
permitted"). Comparator still runs every kernel in its own bubblewrap sandbox. con-ron and NanoDa
run exactly as in replay.py, inside its outer bubblewrap.
"""
import argparse, json, shlex, subprocess, sys
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument('--pkg', type=Path, required=True)
ap.add_argument('--prefix', type=Path, required=True)
ap.add_argument('--logs', type=Path, required=True)
ap.add_argument('--negative', action='store_true')
o = ap.parse_args()
base = o.pkg.resolve()
sys.path.insert(0, str(base))
import replay
from restore import index, need, file_sha

prefix = o.prefix.resolve(); bin = prefix / 'bin'
con = (base / 'rc2/con-ron').resolve()
replay.check_tools(prefix, con)
exp = (base / 'exports').resolve()
meta = index()
sol = exp / 'Solution-bound.ndjson'; challenge = exp / 'Challenge.ndjson'
files = [sol, challenge] + ([exp / 'Altered.ndjson'] if o.negative else [])
def check_inputs():
    for x in files:
        need(file_sha(x) == meta[x.stem]['sha256'], str(x))
check_inputs()
out = o.logs.resolve(); out.mkdir(parents=True, exist_ok=False)
tmp = out / 'tmp'; tmp.mkdir()
keys = ['stock', 'conron2', 'nanoda'] + (['altered', 'original_config'] if o.negative else [])
for tag in keys:
    env = dict(COMPARATOR_BWRAP='/usr/bin/bwrap', LANG='C.UTF-8', LEAN_NUM_THREADS='1', PATH=str(bin) + ':/usr/bin:/bin',
               LEAN_SYSROOT=str(prefix), HOME=str(tmp), TMPDIR=str(tmp))
    common = ['bwrap', '--unshare-all', '--die-with-parent', '--new-session',
              '--ro-bind', '/usr', '/usr', '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/bin', '/bin',
              '--dir', '/home', '--dir', '/root', '--dir', '/run/user', '--dir', '/var/tmp',
              '--ro-bind-try', '/etc/alternatives/which', '/etc/alternatives/which',
              '--symlink', 'usr/lib64', '/lib64', '--proc', '/proc', '--dev', '/dev', '--tmpfs', '/tmp']
    ro = lambda p: ['--ro-bind', str(p), str(p)]
    if tag in ['stock', 'altered', 'original_config']:
        cfg = base / 'comparator.json'; ch = challenge
        if tag == 'altered':
            ch = exp / 'Altered.ndjson'
            x = replay.config()
            x['external_kernels'] = {k: [str(bin / v)] for k, v in [('nanoda', 'nanoda_bin'), ('con-ron', 'con-ron')]}
            cfg = out / 'negative.json'; cfg.write_text(json.dumps(x, indent=2) + '\n')
        if tag == 'original_config':
            cfg = base / 'previous' / 'comparator.json'
        cmd = [bin / 'lake', 'comparator', '--json', '--config', cfg, '--challenge-from-export', ch, '--solution-from-export', sol]
        cwd, suffix = tmp, '.json'
    else:
        cmd = common + ro(sol) + ['--chdir', '/tmp']
        if tag == 'conron2':
            cmd += ro(con) + ['--', con, '--jobs=2', '--verified', '--progress=10s', sol]
        else:
            x = dict(use_stdin=False, export_file_path=str(sol), permitted_axioms=replay.config()['permitted_axioms'],
                     unpermitted_axiom_hard_error=False, num_threads=4, nat_extension=True, string_extension=True)
            cfg = out / 'nano-cfg.json'; cfg.write_text(json.dumps(x, indent=2) + '\n')
            exe = bin / 'nanoda_bin'
            cmd += ro(exe) + ro(cfg) + ['--', exe, cfg]
        cwd, suffix = out, '.log'
    (out / (tag + '.cmd')).write_text(shlex.join(list(map(str, cmd))) + '\n')
    with (out / (tag + suffix)).open('xb') as so, (out / (tag + '.err')).open('xb') as se:
        rc = subprocess.run(cmd, cwd=cwd, env=env, stdout=so, stderr=se if suffix == '.json' else subprocess.STDOUT).returncode
    (out / (tag + '.rc')).write_text(str(rc) + '\n')
    if suffix == '.json':
        need((out / (tag + suffix)).stat().st_size > 0, 'no comparator JSON, inspect ' + str(out / (tag + '.err')))
    replay.expect(out, tag)
check_inputs()
print('bound exports unchanged')
