"""For a target, list the non-OAI modules of its import closure that import OAI modules directly."""
import sys, re, pathlib as pl
args=sys.argv[1:]; k=args.index('--'); roots=[pl.Path(a) for a in args[:k]]; t=args[k+1]
mods={}
for r in roots:
    for f in r.rglob('*.lean'): mods.setdefault('.'.join(f.relative_to(r).with_suffix('').parts), f)
imp=re.compile(r'^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?(\S+)')
def imports(f):
    out=[]; c=0
    for line in f.read_text(encoding='utf-8',errors='replace').splitlines():
        s=line.strip()
        if s.startswith('/-') and '-/' not in s: c=1; continue
        if c:
            if '-/' in s: c=0
            continue
        m=imp.match(line)
        if m: out.append(m.group(1))
        elif s and not s.startswith(('--','/-','module','prelude')): break
    return out
seen=set(); st=[t]; I={}
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m)
    if m in mods: I[m]=imports(mods[m]); st+=I[m]
for m in sorted(I):
    if m.startswith('OAI.'): continue
    o=[x for x in I[m] if x.startswith('OAI.')]
    if o: print(m, '<-', ' '.join(o))
