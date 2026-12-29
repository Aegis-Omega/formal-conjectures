"""Q27 audits AuditHecke and AuditMerge: which roots have a different `references` count from
the package's evidence, compared with the roots that reach AegisERH.EtaRay108.same. No Lean.
Usage: q27_references.py LOCAL_DIR PACKAGE_EVIDENCE_DIR HEADS_REACHING_SAME.json"""
import json,sys
from pathlib import Path
loc,rec=Path(sys.argv[1]),Path(sys.argv[2]);reach=set(json.load(open(sys.argv[3])))
for aud in ('AuditHecke','AuditMerge'):
  L=json.load(open(loc/f'{aud}.json'));R=json.load(open(rec/f'{aud}.json'))
  dif={k:L[k].get('references',0)-R[k].get('references',0) for k in R if L[k].get('references')!=R[k].get('references')}
  other=[k for k in R if any(L[k].get(f)!=R[k].get(f) for f in R[k] if f!='references')]
  print(aud,'roots',len(R),'references differ',len(dif),'by',sorted(set(dif.values())),
        'roots reaching same',len(set(R)&reach),'differing set equals reaching set',set(dif)==set(R)&reach,
        'other fields differing',len(other))
