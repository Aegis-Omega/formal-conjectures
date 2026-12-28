"""Compare ProbeSame.lean outputs with the recorded fingerprint and dependencies of
AegisERH.EtaRay108.same in the reference graph of AEGIS-Q27-AuditEta-diff. No Lean.
Usage: same_compare.py PKG OUT..."""
import sys
from pathlib import Path
pkg=Path(sys.argv[1]);sys.path.append(str(pkg));import compare as c
meta,g=c.material(pkg);n='AegisERH.EtaRay108.same';rfp=tuple(meta['fp'][n]);rd=sorted(g[n][2])
print('recorded fingerprint',rfp,'recorded direct dependencies',len(rd))
for f in sys.argv[2:]:
  fp=deps=None
  for l in open(f):
    if l.startswith('FP\t'):fp=tuple(l.rstrip('\n').split('\t')[2:4])
    if l.startswith('DEPS\t'):deps=sorted(l.rstrip('\n').split('\t')[1].split(','))
  print(Path(f).name,'type hash same',fp[0]==rfp[0],'value hash same',fp[1]==rfp[1],'dependencies same',deps==rd,
        'lost',sorted(set(rd)-set(deps)),'gained',sorted(set(deps)-set(rd)))
