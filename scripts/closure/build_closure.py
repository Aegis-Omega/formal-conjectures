#!/usr/bin/env python3
"""Compile a closure materialized by resolve_closure.py, kernel-check it and audit its axioms.

Run inside the pinned Lean/Mathlib project (`lake env python3 ...`), so `lean` and the Mathlib
oleans are on LEAN_PATH. Extra olean roots (e.g. the Li provider build) go in --lean-path.

  build   SRC [--olean DIR] [-j N] [--select REGEX] [--shard I/N] [--lean-path P ...]
  audit   SRC [--olean DIR]          every `#print axioms` in the logs is standard
  check   SRC MODULE [--olean DIR]   leanchecker --fresh on MODULE
  check   SRC [--select RE] [--shard I/N] [-j J]   leanchecker (no --fresh) on each selected module

A module counts as built only if lean exits 0, its log has no `error:` and no
"declaration uses 'sorry'", and its source has no `sorry`/`admit`/`native_decide`/`axiom`.
A stamp records the source sha256 so a rebuilt olean is never stale.
"""
from __future__ import annotations

import argparse, hashlib, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from resolve_closure import header_imports  # noqa: E402

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'(?<![\w.])(sorry|admit|native_decide)(?![\w.])|^\s*axiom\s', re.M)


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def strip_comments(t: str) -> str:
    t = re.sub(r'/-.*?-/', ' ', t, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', t)


class Closure:
    def __init__(self, src: Path, olean: Path):
        self.src, self.olean = src, olean
        self.order = (src / 'order.txt').read_text().split()
        mods = set(self.order)
        self.deps = {m: [d for d in header_imports(self.path(m).read_text()) if d in mods] for m in self.order}

    def path(self, m: str) -> Path:
        return self.src / (m.replace('.', '/') + '.lean')

    def out(self, m: str, ext: str) -> Path:
        return self.olean / (m.replace('.', '/') + ext)

    def fresh(self, m: str) -> bool:
        st = self.out(m, '.stamp')
        return self.out(m, '.olean').is_file() and st.is_file() and \
            st.read_text().strip() == sha(self.path(m).read_bytes())


def env_with(paths: list[str]) -> dict:
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(paths + [env.get('LEAN_PATH', '')])
    return env


def compile_one(c: Closure, m: str, env: dict) -> tuple[str, bool, str]:
    data = c.path(m).read_bytes()
    bad = FORBIDDEN.search(strip_comments(data.decode()))
    if bad: return m, False, f'forbidden token {bad.group(0).strip()!r}'
    o, log = c.out(m, '.olean'), c.out(m, '.log')
    o.parent.mkdir(parents=True, exist_ok=True)
    p = subprocess.run(['lean', f'--root={c.src}', '-o', str(o), str(c.path(m))],
                       env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log.write_text(p.stdout)
    if p.returncode != 0 or re.search(r'(^|\s)error:', p.stdout) or "declaration uses 'sorry'" in p.stdout:
        o.unlink(missing_ok=True)
        return m, False, p.stdout[-2000:]
    c.out(m, '.stamp').write_text(sha(data) + '\n')
    return m, True, ''


def build(a) -> int:
    c = Closure(Path(a.src), Path(a.olean))
    env = env_with([str(c.olean)] + a.lean_path)
    want = [m for m in c.order if re.search(a.select, m)] if a.select else list(c.order)
    if a.shard:
        i, n = map(int, a.shard.split('/'))
        want = want[i::n]
    want_set = set(want)
    # every dependency outside the selection must already be built
    for m in want:
        for d in c.deps[m]:
            if d not in want_set and not c.fresh(d):
                print(f'MISSING_DEPENDENCY {d} (needed by {m})'); return 1
    todo = [m for m in want if not c.fresh(m)]
    print(f'BUILD selected={len(want)} todo={len(todo)} skip_fresh={len(want) - len(todo)}', flush=True)
    done, failed, running = set(m for m in want if m not in todo), [], {}
    pending = list(todo)
    with ThreadPoolExecutor(a.j) as ex:
        while pending or running:
            for m in list(pending):
                if len(running) >= a.j: break
                if all(d in done or d not in want_set for d in c.deps[m]):
                    pending.remove(m); running[ex.submit(compile_one, c, m, env)] = m
            if not running:
                print('BLOCKED', pending[:5]); return 1
            fin, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in fin:
                m, ok, msg = f.result(); del running[f]
                print(('ok   ' if ok else 'FAIL ') + m, flush=True)
                if ok: done.add(m)
                else: failed.append(m); print(msg)
            if failed: pending.clear()
    print(f'BUILD built={len(done)} failed={len(failed)}')
    return 1 if failed else 0


def audit(a) -> int:
    c = Closure(Path(a.src), Path(a.olean))
    seen, bad = 0, []
    for m in c.order:
        log = c.out(m, '.log')
        if not log.is_file(): bad.append(f'{m}: no log (not built)'); continue
        text = log.read_text()
        for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            seen += 1
            extra = {x.strip() for x in axs.split(',') if x.strip()} - STANDARD
            if extra: bad.append(f'{m}: {name} uses {sorted(extra)}')
        seen += len(re.findall(r"does not depend on any axioms", text))
    for b in bad: print('AXIOM_AUDIT_FAIL', b)
    print(f'AXIOM_AUDIT modules={len(c.order)} probes={seen} failures={len(bad)}')
    return 1 if bad or not seen else 0


def check(a) -> int:
    env = env_with([a.olean] + a.lean_path)
    if a.module:
        p = subprocess.run(['leanchecker', '--fresh', a.module], env=env)
        print(f'LEANCHECKER {a.module} rc={p.returncode}')
        return p.returncode
    # Without --fresh: replay only each selected module's own declarations; its imports
    # are loaded from their .olean files. Every closure module checked in some job
    # covers the closure; Lean core, Mathlib and the Li provider are not replayed.
    c = Closure(Path(a.src), Path(a.olean))
    want = [m for m in c.order if re.search(a.select, m)] if a.select else list(c.order)
    if a.shard:
        i, n = map(int, a.shard.split('/'))
        want = want[i::n]
    def one(m):
        return m, subprocess.run(['leanchecker', m], env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
    failed = []
    with ThreadPoolExecutor(a.j) as ex:
        for m, p in ex.map(one, want):
            print(f'LEANCHECKER {m} rc={p.returncode}', flush=True)
            if p.returncode != 0:
                failed.append(m); print(p.stdout[-2000:])
    print(f'LEANCHECK selected={len(want)} failed={len(failed)}')
    return 1 if failed or not want else 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    for name in ('build', 'audit', 'check'):
        s = sub.add_parser(name); s.add_argument('src'); s.add_argument('--olean')
        s.add_argument('--lean-path', action='append', default=[])
        if name in ('build', 'check'):
            s.add_argument('-j', type=int, default=1); s.add_argument('--select'); s.add_argument('--shard')
        if name == 'check':
            s.add_argument('module', nargs='?')
    a = ap.parse_args()
    a.olean = a.olean or a.src
    return {'build': build, 'audit': audit, 'check': check}[a.cmd](a)


if __name__ == '__main__':
    sys.exit(main())
