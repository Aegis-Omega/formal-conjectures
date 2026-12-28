"""PALOMAR-REVIEW-01: offline checks of the Palomar 437 packages against earlier AEGIS records.

No Lean, no network. Arguments are directories of already unpacked downloads and earlier records.
"""
import argparse, collections, csv, difflib, hashlib, json, pathlib as pl, re, subprocess, sys

a = argparse.ArgumentParser()
for k in ['zips', 'replay', 'source', 'evidence', 'moving', 'join', 'base', 'toolchain', 'joint_owners', 'inert_owners', 'listing']:
    a.add_argument('--' + k, type=pl.Path, required=True)
o = a.parse_args()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
CRED = re.compile(r'Alp[öo]ge|grh-lean|riemann-hypothesis')

print('== A. packages')
for z in sorted(o.zips.glob('*.zip')):
    print(z.name, z.stat().st_size, sha(z))
for d in [o.replay, o.source, o.evidence]:
    rows = [l.split(None, 1) for l in (d / 'SHA256SUMS').read_text().splitlines() if l.strip()]
    ok = sum(sha(d / p.strip()) == h for h, p in rows)
    print(d.name, 'SHA256SUMS', ok, '/', len(rows), 'OK')

print('== B. saved receipts (replay.py --receipts --negative, reads previous/ only)')
r = subprocess.run([sys.executable, '-IB', 'replay.py', '--receipts', '--negative'], cwd=o.replay, capture_output=True, text=True)
print(r.stdout.strip()); print('RC', r.returncode)

print('== C. Drive parts')
listed = {f['name']: (f['id'], f['size']) for f in json.loads((o.replay / 'verified-drive.json').read_text())['files']}
drive = {n: (i, int(s)) for n, i, s in (l.split('\t') for l in o.listing.read_text().splitlines() if l)}
print('verified-drive.json', len(listed), '| Drive listing', len(drive), '| name, id or size mismatches', sorted(n for n in set(listed) | set(drive) if listed.get(n) != drive.get(n)))

print('== D. pinned tools vs installed Lean 4.37.0-rc1')
pins = {}
for f in ['system.sha256', 'isolated.sha256']:
    for l in (o.replay / f).read_text().splitlines():
        h, p = l.split(); pins[p] = h
bad = [p for p, h in pins.items() if not (o.toolchain / p).exists() or sha(o.toolchain / p) != h]
print(len(pins), 'pinned files, mismatches', bad)

print('== E. statements')
def block(path):
    t = path.read_text()
    t = t[t.index('namespace AegisSpec'):t.index('end AegisSpec')]
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    return [' '.join(l.split()) for l in t.splitlines() if l.strip() and not l.startswith('#print')]
ch, st = block(o.source / 'Challenge.lean'), block(o.source / 'src/AegisMovingStatementV1.lean')
print('Challenge AegisSpec block == src/AegisMovingStatementV1 block:', ch == st, '| == Moving package statement:', ch == block(o.moving / 'src/AegisMovingStatementV1.lean'))
off = (o.moving / 'receipt/official.lean.txt').read_text()
def body(t, head, stop):
    i = t.index(head); j = t.index(stop, i + len(head))
    return ' '.join(t[i:j].split())
for name in ['def trivialZeros', 'def IsDedekindZeta', 'def ExtendedRiemannHypothesis']:
    c = (o.source / 'Challenge.lean').read_text()
    print(name, 'Challenge == official:', body(c, name, '\n\n') == body(off, name, '\n\n'))
g_off = body(off, 'theorem generalized_riemann_hypothesis', ':= by')[len('theorem generalized_riemann_hypothesis'):]
g_ch = body((o.source / 'Challenge.lean').read_text(), 'def Generalized : Prop :=', '\n\n')[len('def Generalized : Prop :='):].strip()
g_ch = g_ch.removeprefix('∀ ').replace('(_h', '(h')
i = g_ch.rindex('), ')
g_ch = g_ch[:i] + ') : ' + g_ch[i + 3:]
print('Generalized, binders renamed from _h to h and the comma read as a colon, == official GRH theorem header:', ' '.join(g_ch.split()) == ' '.join(g_off.split()))
print('official RH/GRH/ERH categories:', re.findall(r'@\[category ([a-z ]+),', off))

print('== F. port')
rows = list(csv.DictReader(open(o.source / 'SOURCE_MAP.tsv'), delimiter='\t'))
idx = {}
for root in [o.join, o.base, o.moving / 'src']:
    for p in root.rglob('*.lean'):
        idx.setdefault(sha(p), p)
print('rows', len(rows), '| current sha matches', sum(sha(o.source / r['path']) == r['sha256'] for r in rows), '| changes', dict(collections.Counter(r['change'] for r in rows)))
allowed = re.compile(r'^(module|public import .*|import .*|@\[expose\] public section|public section|end|)$')
outside, missing = [], []
for r in rows:
    if r['sha256'] == r['origin_sha256']: continue
    p0 = idx.get(r['origin_sha256'])
    if p0 is None: missing.append(r['module']); continue
    for line in difflib.unified_diff(p0.read_text().splitlines(), (o.source / r['path']).read_text().splitlines(), lineterm='', n=0):
        if line.startswith(('---', '+++', '@@')): continue
        if not allowed.match(line[1:].strip()): outside.append((r['module'], line))
print('changed modules with origin found', sum(r['sha256'] != r['origin_sha256'] for r in rows) - len(missing), '| origin missing', missing, '| diff lines outside headers', len(outside), outside[:5])
grp = collections.Counter()
for r in rows:
    g = r['module'].split('.')[0]; g = g if g in ('OAI', 'TauCeti') else 'AEGIS and other'
    cur = sha(o.source / r['path'])
    grp[(g, r['change'], 'equals an earlier copy' if cur in idx else 'no earlier copy here')] += 1
for k, v in sorted(grp.items()): print(' ', v, *k)

print('== G. import closure of Solution.lean inside src/')
src = o.source / 'src'
def header_imports(t):
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    out = []
    for l in t.splitlines():
        l = l.split('--')[0].strip()
        if not l or l in ('module', 'prelude'): continue
        m = re.match(r'(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)$', l)
        if not m: break
        out.append(m.group(1))
    return out
seen, stack, ext = set(), header_imports((o.source / 'Solution.lean').read_text()), set()
while stack:
    m = stack.pop()
    if m in seen: continue
    p = src / (m.replace('.', '/') + '.lean')
    if not p.exists(): ext.add(m.split('.')[0]); continue
    seen.add(m); stack += header_imports(p.read_text())
alls = {str(p.relative_to(src))[:-5].replace('/', '.') for p in src.rglob('*.lean')}
print('closure', len(seen), 'of', len(alls), 'src modules; outside src:', sorted(ext))

print('== H. modules whose text names Alpöge, grh-lean or riemann-hypothesis, and their declarations in the kernel closures')
def owners(path):
    return collections.Counter(l.split('\t', 1)[0] for l in open(path, encoding='utf-8'))
J, I = owners(o.joint_owners), owners(o.inert_owners)
print('kernel closures from the MOVING-02 replay: joint', sum(J.values()), '| inert_riemannHypothesis', sum(I.values()))
for m in sorted(alls):
    t = (src / (m.replace('.', '/') + '.lean')).read_text()
    hit = next((l.strip() for l in t.splitlines() if CRED.search(l)), None)
    if hit: print('  %5d %5d  %s | %s' % (I.get(m, 0), J.get(m, 0), m, hit[:150]))
print('owners in New. or Lib. (the grh-lean namespaces): joint', sum(c for m, c in J.items() if m.startswith(('New.', 'Lib.'))), '| inert', sum(c for m, c in I.items() if m.startswith(('New.', 'Lib.'))))

print('== I. evidence graph summary (bind/closed/graph.json)')
g = json.loads((o.evidence / 'bind/closed/graph.json').read_text())
for k in ['export_closure', 'targets_38', 'statements_5']:
    v = g[k]; print(k, v['nodes'], 'nodes', v['axioms'], 'OAI', v['OAI'], 'TauCeti', v['TauCeti'], 'FCU', v['FormalConjecturesUtil'])
for k, v in g['roots'].items():
    print(k, v['nodes'], 'OAI', v['OAI'], 'TauCeti', v['TauCeti'], 'FCU', v['FormalConjecturesUtil'])
