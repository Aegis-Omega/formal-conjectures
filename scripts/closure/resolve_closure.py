#!/usr/bin/env python3
"""One resolver for every Lean import in this repository.

Each module comes from exactly one source carrier, listed in `sources.json`:
  tree       a `.lean` file tracked here (dotted path, or a unique flat stem)
  src_dir    `*.lean.src` / `*.lean.txt` copies of external sources
  archive    members of a tracked `.tar.gz`
  adapter    a tracked file that stands in for a module name
  generated  modules produced by a tracked generator (not committed)
  external   packages provided by lake (Mathlib, ...) or the pinned Li provider

A flat name with two different contents is an error, never a silent choice.
One file reached under two spellings gets one canonical name; `closure`
rewrites imports to it, so no module is compiled twice.

  gate                         every import of every tracked .lean resolves
  closure ROOT... --out DIR    materialize the closure of ROOT in build order
"""
from __future__ import annotations
import argparse, hashlib, io, json, re, subprocess, sys, tarfile, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
CONFIG = json.loads((Path(__file__).with_name('sources.json')).read_text())


def git(*args: str) -> bytes:
    return subprocess.check_output(['git', '-C', str(ROOT), *args])


def tracked() -> list[str]:
    return git('ls-files', '-z').decode().split('\0')


def header_imports(text: str) -> list[str]:
    """Imports of the module header (one name per `import`); stops at the first command."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text[i].isspace():
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j
        elif text.startswith('/-', i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith('/-', i): depth += 1; i += 2
                elif text.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
        else:
            m = re.match(r'(?:(?:public|private|meta)\s+)*import\s+(?:(?:runtime|all)\s+)?((?:[A-Za-z_][\w]*|«[^»]*»)(?:\.(?:[A-Za-z_][\w]*|«[^»]*»))*)', text[i:])
            if m:
                out.append(m.group(1).replace("«", "").replace("»", "")); i += m.end()
            elif re.match(r'(?:prelude|module)\b', text[i:]):
                i += re.match(r'\w+', text[i:]).end()
            else:
                break
    return out


LICENSE_RE = re.compile(rb'\A\s*/-\s*Copyright[^\n]*\n(?:.*?\n)*?-/\s*', re.S)


def body_sha(data: bytes) -> str:
    """Content identity modulo a leading Apache licence block and surrounding whitespace."""
    return hashlib.sha256(LICENSE_RE.sub(b'', data, count=1).strip()).hexdigest()


class Entry:
    def __init__(self, carrier: str, path: str, data: bytes):
        self.carrier, self.path, self.data = carrier, path, data
        self.sha = hashlib.sha256(data).hexdigest()


class Index:
    def __init__(self):
        files = tracked()
        self.files = set(files)
        self._bases: dict[str, dict] = {}
        self._zips: dict[str, dict] = {}
        self.dotted: dict[str, Entry] = {}
        self.flat: dict[str, list[Entry]] = {}
        self._cache: dict[str, bytes] = {}
        for f in files:
            if f.endswith('.lean'):
                e = Entry('tree', f, b'')
                self.dotted[f[:-5].replace('/', '.')] = e
                self.flat.setdefault(f.rsplit('/', 1)[-1][:-5], []).append(e)
        for c in CONFIG['src_dirs']:
            for f in files:
                if f.startswith(c.rstrip('/') + '/') and re.search(r'\.lean\.(src|txt)$', f):
                    stem = re.sub(r'\.lean\.(src|txt)$', '', f.rsplit('/', 1)[-1])
                    self.flat.setdefault(stem, []).append(Entry('src_dir', f, b''))
        for a in CONFIG['archives']:
            with tarfile.open(fileobj=io.BytesIO((ROOT / a).read_bytes())) as t:
                for m in t.getmembers():
                    if m.isfile() and m.name.endswith('.lean'):
                        stem = m.name.rsplit('/', 1)[-1][:-5]
                        self.flat.setdefault(stem, []).append(Entry('archive', a + '!' + m.name, t.extractfile(m).read()))
        self.generated = [(re.compile(p + '$'), g) for p, g in CONFIG['generated'].items()]

    def load(self, e: Entry) -> bytes:
        if e.carrier in ('tree', 'src_dir', 'adapter') and not e.data:
            e.data = (ROOT / e.path).read_bytes(); e.sha = hashlib.sha256(e.data).hexdigest()
        return e.data

    def base(self, sha: str) -> dict:
        if sha not in self._bases:
            self._bases[sha] = json.loads((HERE / 'bases' / f'{sha}.json').read_text())['modules']
        return self._bases[sha]

    def zip_member(self, archive: str, stem: str):
        if archive not in self._zips:
            idx: dict[str, list[Entry]] = {}
            with zipfile.ZipFile(ROOT / archive) as z:
                for n in z.namelist():
                    if n.endswith('.lean'):
                        idx.setdefault(n.rsplit('/', 1)[-1][:-5], []).append(Entry('archive', f'{archive}!{n}', z.read(n)))
            self._zips[archive] = idx
        es = self._zips[archive].get(stem, [])
        if len({body_sha(e.data) for e in es}) > 1:
            raise LookupError(f'AMBIGUOUS {stem} ' + ' '.join(e.path for e in es))
        return es[0] if es else None

    def manifest_names(self, manifest: str) -> set[str]:
        return {l.split()[-1][:-5] for l in (ROOT / manifest).read_text().splitlines() if l.strip().endswith('.lean')}

    def base_path(self, sha: str) -> str:
        return json.loads((HERE / 'bases' / f'{sha}.json').read_text())['path']

    def resolve(self, name: str, importer: str | None = None):
        """-> (canonical, Entry) | ('external', None) | ('generated', generator); raises on error.

        Flat names resolve in the importer's build context first: the ordered overlay stack its
        directory belongs to (as the replay workflows layer them), else its own directory.
        Only outside such a context must the stem be unique (modulo licence header)."""
        top = name.split('.')[0]
        if top in CONFIG['external']:
            return 'external', None
        if name in CONFIG['adapters']:
            p = CONFIG['adapters'][name]
            if p not in self.files: raise LookupError(f'ADAPTER_MISSING {name} {p}')
            return name, Entry('adapter', p, b'')
        for rx, g in self.generated:
            if rx.match(name.split('.')[-1]):
                if g not in self.files: raise LookupError(f'GENERATOR_MISSING {name} {g}')
                return 'generated', g
        if name in self.dotted:
            return name, self.dotted[name]
        stem = name.split('.')[-1]
        if '.' in name and not name.startswith(tuple(CONFIG['flat_alias_prefixes'])):
            raise LookupError(f'UNRESOLVED {name}')
        cands = self.flat.get(stem, [])
        if importer is not None:
            d = importer.rsplit('/', 1)[0] if '/' in importer else ''
            ctx = next((c for c in CONFIG['contexts']
                        if d in c.get('dirs', []) or any(importer.startswith(x) for x in c.get('prefixes', []))), None)
            if ctx and d in ctx.get('dirs', []):
                order = ctx['dirs']
            else:
                order = [d if s == '@self' else s for s in (ctx or {}).get('search', ['@self'])]
            for sd in order:
                hit = [e for e in cands if e.carrier == 'tree' and e.path == f'{sd}/{stem}.lean']
                if hit: return hit[0].path[:-5].replace('/', '.'), hit[0]
            if ctx and stem in self.base(ctx['base']):
                return 'base', (ctx['base'], stem)
            for sc in CONFIG['scoped']:
                if not importer.startswith(sc['prefix']): continue
                for sd in sc.get('search', []):
                    hit = [e for e in cands if e.carrier == 'tree' and e.path == f'{sd}/{stem}.lean']
                    if hit: return hit[0].path[:-5].replace('/', '.'), hit[0]
                for a in sc.get('archives', []):
                    e = self.zip_member(a, stem)
                    if e: return stem, e
                if 'manifest' in sc and stem in self.manifest_names(sc['manifest']):
                    if sc['generator'] not in self.files: raise LookupError(f'GENERATOR_MISSING {name} {sc["generator"]}')
                    return 'generated', sc['generator']
        if not cands: raise LookupError(f'UNRESOLVED {name}')
        by_sha: dict[str, list[Entry]] = {}
        for e in cands:
            self.load(e); by_sha.setdefault(body_sha(e.data), []).append(e)
        if len(by_sha) > 1:
            raise LookupError(f'AMBIGUOUS {name} ' + ' '.join(f'{e.carrier}:{e.path}' for e in cands))
        group = next(iter(by_sha.values()))
        trees = sorted((e for e in group if e.carrier == 'tree'), key=lambda e: e.path)
        if trees:
            e = trees[0]; return e.path[:-5].replace('/', '.'), e
        e = sorted(group, key=lambda e: e.path)[0]
        return stem, e


def gate(ix: Index) -> int:
    errors, spellings, known = [], {}, set()
    lean = sorted(f for f in ix.files if f.endswith('.lean'))
    skip = tuple(CONFIG['gate_skip'])
    for f in lean:
        if f.startswith(skip): continue
        for name in header_imports((ROOT / f).read_text(errors='replace')):
            try:
                canon, e = ix.resolve(name, f)
            except LookupError as err:
                k = CONFIG['known_unresolved'].get(name)
                if k and f in k['importers']:
                    known.add(name); continue
                errors.append(f'{f}: {err}'); continue
            if isinstance(e, Entry):
                spellings.setdefault(canon, set()).add(name)
    aliases = {c: s for c, s in spellings.items() if len(s) > 1}
    uniq = {}
    for line in errors:
        f, err = line.split(': ', 1)
        key = err.split()[0] + ' ' + err.split()[1]
        uniq.setdefault(key, (err, []))[1].append(f)
    for key, (err, fs) in sorted(uniq.items()):
        print(f'{err}  <- {fs[0]}' + (f' (+{len(fs)-1})' if len(fs) > 1 else ''))
    print(f'GATE distinct_errors={len(uniq)} known_unresolved={len(known)} (listed in sources.json)')
    stale = sorted(set(CONFIG['known_unresolved']) - known)
    for s in stale: print(f'STALE_KNOWN {s} (now resolves or no longer imported: remove it from sources.json)')
    errors += [f'sources.json: STALE_KNOWN {s}' for s in stale]
    print(f'GATE files={len(lean)} errors={len(errors)} multi_spelling_modules={len(aliases)}')
    allowed = CONFIG['allowed_aliases']
    new_alias = False
    for c, s in sorted(aliases.items()):
        ok = sorted(s) == sorted(allowed.get(c, []))
        new_alias |= not ok
        print(f'  alias {c} <- {sorted(s)}' + ('  (allowed)' if ok else '  NEW_ALIAS'))
    return 1 if errors or new_alias else 0


def git_at(repo: Path, sha: str, path: str) -> bytes:
    return subprocess.run(['git', '-C', str(repo), 'show', f'{sha}:{path}'], check=True, capture_output=True).stdout


def closure(ix: Index, roots: list[str], out: Path, generated_dir: Path | None, aegis: Path | None) -> int:
    order, seen, active, manifest = [], {}, set(), []

    def visit(name: str, importer: str | None = None) -> str | None:
        canon, e = ix.resolve(name, importer)
        if canon == 'external': return None
        if canon == 'base':
            sha, stem = e
            if not aegis: raise LookupError(f'BASE_NEEDS_AEGIS {name} @{sha}')
            data = git_at(aegis, sha, ix.base_path(sha) + stem + '.lean')
            if hashlib.sha256(data).hexdigest() != ix.base(sha)[stem]:
                raise LookupError(f'BASE_HASH_MISMATCH {stem} @{sha}')
            canon, e = stem, Entry('base', f'{sha}:{stem}', data)
        if canon == 'generated':
            stem = name.split('.')[-1]
            p = (generated_dir / (stem + '.lean')) if generated_dir else None
            if not p or not p.is_file(): raise LookupError(f'GENERATED_NOT_PRESENT {name} (run {e})')
            canon, e = stem, Entry('generated', str(p), p.read_bytes())
        if canon in seen: return canon
        if canon in active: raise LookupError(f'CYCLE {canon}')
        active.add(canon)
        data = ix.load(e) if e.carrier not in ('generated', 'base') else e.data
        text = data.decode()
        rewrites = {}
        for dep in header_imports(text):
            c = visit(dep, e.path if e.carrier in ('tree', 'src_dir') else importer)
            if c is not None and c != dep: rewrites[dep] = c
        for old, new in rewrites.items():
            text = re.sub(r'(^|\s)import(\s+(?:[\w.]+\s+)*?)' + re.escape(old) + r'(?=\s|$)',
                          lambda m: m.group(1) + 'import' + m.group(2) + new, text, count=1, flags=re.M)
        active.discard(canon); seen[canon] = True; order.append(canon)
        dst = out / (canon.replace('.', '/') + '.lean'); dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(text)
        manifest.append({'module': canon, 'carrier': e.carrier, 'origin': e.path,
                         'origin_sha256': hashlib.sha256(data).hexdigest(),
                         'import_rewrites': rewrites})
        return canon

    for r in roots: visit(r)
    (out / 'closure.json').write_text(json.dumps(manifest, indent=1) + '\n')
    (out / 'order.txt').write_text('\n'.join(order) + '\n')
    print(f'CLOSURE modules={len(order)} rewritten={sum(1 for m in manifest if m["import_rewrites"])}')
    return 0


def verify_bases(aegis: Path) -> int:
    bad = 0
    for f in sorted((HERE / 'bases').glob('*.json')):
        b = json.loads(f.read_text())
        names = git_ls(aegis, b['commit'], b['path'])
        if sorted(names) != sorted(b['modules']):
            print(f'BASE_LISTING_MISMATCH {b["commit"]}'); bad += 1
        for stem, h in b['modules'].items():
            if hashlib.sha256(git_at(aegis, b['commit'], b['path'] + stem + '.lean')).hexdigest() != h:
                print(f'BASE_HASH_MISMATCH {b["commit"]} {stem}'); bad += 1
        print(f'BASE {b["commit"]} modules={len(b["modules"])}')
    return 1 if bad else 0


def git_ls(repo: Path, sha: str, path: str) -> list[str]:
    out = subprocess.run(['git', '-C', str(repo), 'ls-tree', '--name-only', sha, path],
                         check=True, capture_output=True, text=True).stdout.split()
    return [n.rsplit('/', 1)[1][:-5] for n in out if n.endswith('.lean')]


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    sub.add_parser('gate')
    v = sub.add_parser('verify-bases'); v.add_argument('--aegis', required=True)
    c = sub.add_parser('closure'); c.add_argument('roots', nargs='+'); c.add_argument('--out', required=True)
    c.add_argument('--generated-dir'); c.add_argument('--aegis', help='AEGIS-OMEGA clone holding the pinned base commits')
    a = ap.parse_args(); ix = Index()
    if a.cmd == 'gate': return gate(ix)
    if a.cmd == 'verify-bases': return verify_bases(Path(a.aegis))
    try:
        return closure(ix, a.roots, Path(a.out), Path(a.generated_dir) if a.generated_dir else None,
                       Path(a.aegis) if a.aegis else None)
    except LookupError as err:
        print(err, file=sys.stderr); return 1


if __name__ == '__main__':
    sys.exit(main())
