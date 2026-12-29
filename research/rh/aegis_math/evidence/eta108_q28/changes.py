"""Changed nodes, and the roots whose name sets change, between the reference graph of
AEGIS-Q27-AuditEta-diff and a local export. Uses its compare.py. No Lean.
Usage: changes.py PKG TSV TAG"""
import sys,collections
from pathlib import Path
pkg=Path(sys.argv[1]);sys.path.append(str(pkg));import compare as c
meta,g=c.material(pkg);tag=sys.argv[3];ref=c.useContext(meta,g,tag,False);obs=c.readtsv(Path(sys.argv[2]))
heads=sorted(set(meta['digests']['base'])-set(meta['tags']['Masks'])) if tag=='joint' else meta['tags'][tag]
A=c.closure(ref,heads);B=c.closure(obs,heads)
x={k:ref[k] for k in A if k in ref};y={k:obs[k] for k in B if k in obs}
tc,oc=c.find_changes(x,y)
print(tag,'heads',len(heads),'closure reference',len(A),'local',len(B),'rows only in reference',len(x.keys()-y.keys()),'only local',len(y.keys()-x.keys()))
print('nodes with changed kind or direct dependencies',sorted(tc),'owner changes',sorted(oc))
def rev(G):
  p=collections.defaultdict(set)
  for k,(m,t,ds) in G.items():
    for d in ds:p[d].add(k)
  return p
pr,po=rev(x),rev(y);H=set(heads)
def up(p,n):
  s={n};q=[n]
  while q:
    for v in p.get(q.pop(),()):
      if v not in s:s.add(v);q.append(v)
  return s
touched=set().union(*[up(pr,n)&H for n in tc]) if tc else set()
changed={}
for n in sorted(tc):
  lost=sorted(set(x[n][2])-set(y[n][2]));gain=sorted(set(y[n][2])-set(x[n][2]))
  print(' ',n,'owner',x[n][0],'lost',lost,'gained',gain)
  for nm in lost+gain:
    a=up(pr,nm)&H;b=up(po,nm)&H
    for r in a-b:changed.setdefault(r,[]).append('-'+nm)
    for r in b-a:changed.setdefault(r,[]).append('+'+nm)
print('heads reaching a changed node',len(touched))
print('heads whose name set changes',len(changed))
for r in sorted(changed):print('  ',r,changed[r])
