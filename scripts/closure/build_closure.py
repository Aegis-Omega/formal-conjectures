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
A build receipt binds source, local import objects, output parts, log, and
the ordered external Lean environment. A source stamp alone is never
sufficient for reuse.
"""
from __future__ import annotations

import argparse, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from resolve_closure import header_imports  # noqa: E402
import closure_integrity as integrity  # noqa: E402

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'(?<![\w.])(sorry|admit|native_decide)(?![\w.])|^\s*axiom\s', re.M)


def strip_comments(t: str) -> str:
    t = re.sub(r'/-.*?-/', ' ', t, flags=re.S)
    return re.sub(r'--[^\n]*', ' ', t)


class Closure:
    def __init__(self, src: Path, olean: Path, env=None):
        self.src, self.olean = src, olean
        self.order = (src / 'order.txt').read_text().split()
        mods = set(self.order)
        if not self.order or len(mods) != len(self.order):
            raise ValueError('DUPLICATE_OR_EMPTY_ORDER')
        if any('/' in m or '\\' in m or not all(m.split('.')) for m in self.order):
            raise ValueError('INVALID_MODULE_PATH')
        self.deps = {m: [d for d in header_imports(self.path(m).read_text()) if d in mods] for m in self.order}
        seen = set()
        for m in self.order:
            if not set(self.deps[m]) <= seen:
                raise ValueError(f'NON_TOPOLOGICAL_ORDER {m}')
            seen.add(m)
        self.env = env if env is not None else env_with([str(olean)])
        self.context = self.context_now()

    def context_now(self):
        roots = integrity.search_roots(self.env)
        if not roots or Path(roots[0]).resolve() != self.olean.resolve():
            raise ValueError('CLOSURE_ROOT_NOT_FIRST')
        return integrity.canonical_hash(integrity.external_context(self.olean, self.env, roots[1:]))

    def stable(self):
        return self.context == self.context_now()

    def path(self, m: str) -> Path:
        return self.src / (m.replace('.', '/') + '.lean')

    def out(self, m: str, ext: str) -> Path:
        return self.olean / (m.replace('.', '/') + ext)

    def fresh_set(self) -> set[str]:
        return integrity.fresh_set(self)


def selection(c, a):
    want = [m for m in c.order if re.search(a.select, m)] if a.select else list(c.order)
    if a.shard:
        i, n = map(int, a.shard.split('/'))
        if not 0 <= i < n:
            raise ValueError('INVALID_SHARD')
        want = want[i::n]
    if not want or a.j <= 0:
        raise ValueError('EMPTY_SELECTION_OR_INVALID_JOBS')
    return want


def env_with(paths: list[str]) -> dict:
    env = dict(os.environ)
    env['LEAN_PATH'] = os.pathsep.join(paths + integrity.search_roots(env))
    return env


def compile_one(c: Closure, m: str, env: dict) -> tuple[str, bool, str]:
    try:
        before = integrity.inputs(c, m)
        integrity.invalidate(c, m)
        data = c.path(m).read_bytes()
        bad = FORBIDDEN.search(strip_comments(data.decode()))
        if bad: return m, False, f'forbidden token {bad.group(0).strip()!r}'
        o, log = c.out(m, '.olean'), c.out(m, '.log')
        o.parent.mkdir(parents=True, exist_ok=True)
        p = subprocess.run(['lean', '--trust=0', f'--root={c.src}', '-o', str(o), str(c.path(m))],
                           env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        log.write_text(p.stdout)
        if p.returncode != 0 or re.search(r'(^|\s)error:', p.stdout) or "declaration uses 'sorry'" in p.stdout:
            integrity.invalidate(c, m)
            return m, False, p.stdout[-2000:]
        integrity.seal(c, m, before)
        return m, True, ''
    except (OSError, ValueError) as error:
        integrity.invalidate(c, m)
        return m, False, str(error)


def build(a) -> int:
    env = env_with([a.olean] + a.lean_path)
    c = Closure(Path(a.src), Path(a.olean), env)
    want = selection(c, a)
    fresh = c.fresh_set()
    want_set = set(want)
    # every dependency outside the selection must already be built
    for m in want:
        for d in c.deps[m]:
            if d not in want_set and d not in fresh:
                print(f'MISSING_DEPENDENCY {d} (needed by {m})'); return 1
    todo = [m for m in want if m not in fresh]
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
    if not c.stable():
        for m in todo:
            integrity.invalidate(c, m)
        print('BUILD_EXTERNAL_CONTEXT_CHANGED')
        return 1
    if not set(want) <= c.fresh_set():
        print('BUILD_STALE_OUTPUT')
        return 1
    print(f'BUILD built={len(done)} failed={len(failed)}')
    return 1 if failed else 0


def audit(a) -> int:
    env = env_with([a.olean] + a.lean_path)
    c = Closure(Path(a.src), Path(a.olean), env)
    seen, bad = 0, []
    fresh = c.fresh_set()
    for m in c.order:
        if m not in fresh: bad.append(f'{m}: stale or unsealed build'); continue
        log = c.out(m, '.log')
        if not log.is_file(): bad.append(f'{m}: no log (not built)'); continue
        text = log.read_text()
        for name, axs in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
            seen += 1
            extra = {x.strip() for x in axs.split(',') if x.strip()} - STANDARD
            if extra: bad.append(f'{m}: {name} uses {sorted(extra)}')
        seen += len(re.findall(r"does not depend on any axioms", text))
    if not c.stable() or not set(c.order) <= c.fresh_set():
        bad.append('audit inputs changed')
    for b in bad: print('AXIOM_AUDIT_FAIL', b)
    print(f'AXIOM_AUDIT modules={len(c.order)} probes={seen} failures={len(bad)}')
    return 1 if bad or not seen else 0


def check(a) -> int:
    env = env_with([a.olean] + a.lean_path)
    c = Closure(Path(a.src), Path(a.olean), env)
    fresh = c.fresh_set()
    if a.module:
        if a.module not in fresh:
            print(f'STALE_CHECK_TARGET {a.module}'); return 1
        p = subprocess.run(['leanchecker', '--fresh', a.module], env=env)
        rc = p.returncode
        if not c.stable() or a.module not in c.fresh_set():
            print('CHECK_INPUT_CHANGED')
            rc = rc or 1
        print(f'LEANCHECKER {a.module} rc={rc}')
        return rc
    # Without --fresh: replay only each selected module's own declarations; its imports
    # are loaded from their .olean files. Every closure module checked in some job
    # covers the closure; Lean core, Mathlib and the Li provider are not replayed.
    want = selection(c, a)
    if not set(want) <= fresh:
        print('STALE_CHECK_TARGETS', sorted(set(want) - fresh)); return 1
    def one(m):
        return m, subprocess.run(['leanchecker', m], env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True)
    failed = []
    with ThreadPoolExecutor(a.j) as ex:
        for m, p in ex.map(one, want):
            print(f'LEANCHECKER {m} rc={p.returncode}', flush=True)
            if p.returncode != 0:
                failed.append(m); print(p.stdout[-2000:])
    if not c.stable() or not set(want) <= c.fresh_set():
        print('CHECK_INPUT_CHANGED')
        return 1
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
    try:
        return {'build': build, 'audit': audit, 'check': check}[a.cmd](a)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        print(f'CLOSURE_FAIL {error}', file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
