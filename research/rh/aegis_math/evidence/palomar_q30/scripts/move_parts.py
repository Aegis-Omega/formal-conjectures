import hashlib,json,sys,shutil
from pathlib import Path as P
idx,src,dst=map(P,sys.argv[1:4])
want={(f['size'],f['sha256']):f['name'] for f in json.loads(idx.read_bytes())['files']}
for b in sorted(src.glob('mcp-Google_Drive-blob-*')):
    s=b.stat().st_size; h=hashlib.sha256(b.read_bytes()).hexdigest()
    n=want.get((s,h))
    if n is None: print('UNMATCHED',b.name,s,h[:16]); continue
    t=dst/n
    if t.exists(): b.unlink(); print('dup',n); continue
    shutil.move(str(b),str(t)); print('ok',n)
print('have',len(list(dst.glob('*.zip'))),'/',len(want))
