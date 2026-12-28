#!/usr/bin/env python3
"""Move downloaded Drive blobs into the parts directory under their manifest name.
Each blob is identified only by size and SHA-256 from receipt/graph/binaries.json."""
import hashlib,json,shutil,sys
from pathlib import Path as P
manifest,src,dst=map(P,sys.argv[1:4])
want={(r['bytes'],r['sha256']):n for n,r in json.loads(manifest.read_text()).items()}
moved=0
for f in sorted(src.glob('mcp-Google_Drive-blob-*.zip')):
    with f.open('rb') as h:d=hashlib.file_digest(h,'sha256').hexdigest()
    n=want.get((f.stat().st_size,d))
    if n is None:continue
    t=dst/n
    if t.exists():f.unlink();continue
    shutil.move(str(f),str(t));moved+=1
have=sorted(p.name for p in dst.glob('*.zip'))
print('moved',moved,'have',len(have),'of',len(want))
print('missing',sorted(set(want.values())-set(have)))
