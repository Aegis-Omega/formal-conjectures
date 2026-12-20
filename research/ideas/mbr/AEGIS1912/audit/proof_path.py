#!/usr/bin/env python3
"""Read only queries in this archived Lean term, following the 1812 interface.
Absence is relative to this proof, never a theorem of independence.
"""
from array import array
import argparse,collections,hashlib,lzma,sys
from pathlib import Path

DIGEST = "9cfbcada6cb450c4c867d696a6874d9a21db8e5f16855e2932bff26e15fee465"
PACKED = "80f15df123082b021b583ab7eed86146c6d061dd8e5a42417d6aa639e0b67cd3"

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("graph", type=Path, help="AEGIS-1912-Scope.tsv.xz or its uncompressed TSV")
    p.add_argument("--goal", default="AegisOmega.riemannHypothesis")
    p.add_argument("--ask", action="append", required=True)
    p.add_argument("--path", action="store_true")
    args = p.parse_args()
    sha=digest(args.graph)
    if sha not in (DIGEST, PACKED):
        sys.exit("STOP wrong scope checksum")
    names, index, rows = [], {}, []
    streamhash=hashlib.sha256()
    with (lzma.open if sha==PACKED else open)(args.graph, "rb") as src:
        for line in src:
            streamhash.update(line)
            name, *refs = line.decode().rstrip("\n").split("\t")
            if name in index or len(refs)!=3:
                sys.exit("STOP malformed graph")
            index[name]=len(names)
            names.append(name)
            rows.append(tuple(array("I", map(int,r.split(","))) if r else () for r in refs))
    if streamhash.hexdigest()!=DIGEST or len(names)!=218431:
        sys.exit("STOP unexpected coverage")
    if args.goal not in index:
        sys.exit("UNKNOWN_GOAL "+args.goal)
    root = index[args.goal]
    pred={root:None}
    q=collections.deque([root])
    while q:
        v=q.popleft()
        for kind,ns in zip(("TYPE","BODY","STRUCTURAL"),rows[v]):
            for k in ns:
                if k not in pred:
                    pred[k]=(v,kind)
                    q.append(k)
    print("GOAL",args.goal, "REACHED",len(pred),"INCLUDING_ROOT")
    for a in args.ask:
        k=index.get(a)
        if k is None:
            print("OUTSIDE_SLICE",a)
        elif k not in pred:
            print("NO_PATH",a)
        else:
            links=[]
            while k!=root:
                u,kind=pred[k]
                links.append((kind,names[k]))
                k=u
            print("FOUND",a,"LENGTH",len(links))
            if args.path:
                print(args.goal)
                for edge,dep in reversed(links):
                    print("  --"+edge+"--> "+dep)
if __name__=="__main__":
    main()
