"""Content-bound closure cache and shared ordered Lean environment fingerprint."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

PARTS = ('.olean', '.olean.server', '.olean.private')
RECEIPT = '.olean.build.json'
SCHEMA = 'aegis.closure-build.v3'


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'MISSING_OR_UNSAFE_FILE {path}')
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def canonical_hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def search_roots(env):
    value = env.get('LEAN_PATH', '')
    roots = value.split(os.pathsep) if value else []
    if any(not item for item in roots):
        raise ValueError('EMPTY_IMPORT_ROOT')
    return roots


def walk_objects(directory):
    def raise_error(error):
        raise error
    for base, dirs, files in os.walk(directory, onerror=raise_error):
        base = Path(base)
        if any((base / name).is_symlink() for name in dirs):
            raise ValueError(f'IMPORT_DIRECTORY_SYMLINK {base}')
        for name in files:
            if name.endswith(PARTS):
                yield base / name


def verify_local_root(c):
    """An undeclared local object must never shadow an external import."""
    root = c.olean.resolve()
    if not root.exists():
        return
    if not root.is_dir():
        raise ValueError(f'CLOSURE_ROOT_NOT_DIRECTORY {root}')
    allowed = {c.out(m, ext).relative_to(c.olean).as_posix()
               for m in c.order for ext in PARTS}
    for path in walk_objects(root):
        rel = path.relative_to(root).as_posix()
        if rel not in allowed:
            raise ValueError(f'UNDECLARED_LOCAL_OBJECT {rel}')


def external_context(local_root, env, roots=None):
    """Hash the actual compiler, checker and ordered external import objects.

    Absolute runner paths are deliberately omitted from the fingerprint. A
    missing Lake output directory is distinct from an existing empty directory.
    The closure's output root is never fingerprinted as an external input.
    This is a content consistency check, not a sandbox for untrusted compilers.
    """
    roots = search_roots(env) if roots is None else list(roots)
    local = Path(local_root).resolve()
    prefix_text = subprocess.check_output(['lean', '--print-prefix'], env=env, text=True).strip()
    if not prefix_text:
        raise ValueError('EMPTY_LEAN_PREFIX')
    prefix = Path(prefix_text).resolve()
    sysroot = prefix / 'lib' / 'lean'
    if not sysroot.is_dir():
        raise ValueError('MISSING_LEAN_SYSROOT')
    records = []
    # Memoize only within this scan. Keep every ordered search slot, including
    # duplicates; subsequent context checks always reread all distinct roots.
    scanned = {}
    for entry in [*roots, str(sysroot)]:
        directory = Path(entry).resolve()
        if directory == local or directory in local.parents or local in directory.parents:
            raise ValueError(f'IMPORT_ROOT_OVERLAPS_CLOSURE {directory}')
        if directory not in scanned:
            rows = []
            if directory.exists():
                if not directory.is_dir():
                    raise ValueError(f'IMPORT_ROOT_NOT_DIRECTORY {directory}')
                for path in walk_objects(directory):
                    rows.append((path.relative_to(directory).as_posix(), digest(path.resolve(strict=True))))
            scanned[directory] = {'present': directory.is_dir(), 'count': len(rows),
                                  'sha256': canonical_hash(sorted(rows))}
        records.append(dict(scanned[directory]))
    if not records[-1]['count']:
        raise ValueError('EMPTY_SYSROOT_OBJECT_SET')
    launchers = {}
    for name in ('lean', 'leanchecker'):
        launcher = shutil.which(name, path=env.get('PATH'))
        if not launcher:
            raise ValueError(f'MISSING_TOOL {name}')
        launchers[name] = digest(Path(launcher).resolve(strict=True))
    return {'lean': subprocess.check_output(['lean', '--version'], env=env, text=True).strip(),
            'launchers': launchers,
            'binaries': {name: digest((prefix / 'bin' / name).resolve(strict=True))
                         for name in ('lean', 'leanchecker')},
            'roots': records}


def objects(c, m):
    return {ext: digest(c.out(m, ext)) for ext in PARTS
            if ext == '.olean' or c.out(m, ext).exists() or c.out(m, ext).is_symlink()}


def inputs(c, m):
    return {'context': c.context, 'source': digest(c.path(m)),
            'imports': {d: objects(c, d) for d in c.deps[m]}}


def record(c, m):
    return {'schema': SCHEMA, **inputs(c, m), 'objects': objects(c, m),
            'log': digest(c.out(m, '.log'))}


def fresh_set(c):
    """One topological pass. A dirty ancestor invalidates every dependent."""
    verify_local_root(c)
    fresh = set()
    verified_objects = {}
    for m in c.order:
        if any(d not in fresh for d in c.deps[m]):
            continue
        try:
            p = c.out(m, RECEIPT)
            if p.is_symlink() or not p.is_file():
                continue
            stamp = c.out(m, '.stamp')
            source = digest(c.path(m))
            if stamp.is_symlink() or stamp.read_text().strip() != source:
                continue
            parts = objects(c, m)
            expected = {'schema': SCHEMA, 'context': c.context, 'source': source,
                        'imports': {d: verified_objects[d] for d in c.deps[m]},
                        'objects': parts, 'log': digest(c.out(m, '.log'))}
            if json.loads(p.read_text()) == expected:
                fresh.add(m)
                verified_objects[m] = parts
        except (OSError, ValueError, TypeError):
            continue
    return fresh


def invalidate(c, m):
    # A failed or interrupted build must not leave usable old success evidence.
    for ext in ('.stamp', RECEIPT, *PARTS, '.ilean'):
        c.out(m, ext).unlink(missing_ok=True)


def seal(c, m, before):
    current = record(c, m)
    if any(current[k] != value for k, value in before.items()):
        raise ValueError(f'BUILD_INPUT_CHANGED {m}')
    p = c.out(m, RECEIPT)
    tmp = p.with_suffix('.tmp')
    tmp.write_text(json.dumps(current, sort_keys=True, separators=(',', ':')) + '\n')
    tmp.replace(p)
    # Keep the source-only stamp format for existing consumers; it is no longer
    # sufficient on its own. Publish it last, after successful object sealing.
    c.out(m, '.stamp').write_text(current['source'] + '\n')
