"""Content-bound local closure cache. External roots are audited by Krein receipts."""
from __future__ import annotations

import hashlib
import json

PARTS = ('.olean', '.olean.server', '.olean.private')
RECEIPT = '.olean.build.json'
SCHEMA = 'aegis.closure-build.v2'


def digest(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f'MISSING_OR_UNSAFE_FILE {path}')
    h = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def objects(c, m):
    return {ext: digest(c.out(m, ext)) for ext in PARTS
            if ext == '.olean' or c.out(m, ext).exists() or c.out(m, ext).is_symlink()}


def inputs(c, m):
    return {'source': digest(c.path(m)), 'imports': {d: objects(c, d) for d in c.deps[m]}}


def record(c, m):
    return {'schema': SCHEMA, **inputs(c, m), 'objects': objects(c, m),
            'log': digest(c.out(m, '.log'))}


def fresh_set(c):
    """One topological pass. A dirty ancestor invalidates every dependent."""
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
            expected = {'schema': SCHEMA, 'source': source,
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
