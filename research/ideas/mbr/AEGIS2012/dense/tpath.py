"""Read the complete seven-sixths proof graph from the prior scope and the small delta.

Edges describe the executed proof. Their existence records usage, not necessity.
"""
from array import array
from collections import deque
from pathlib import Path as P
import hashlib,lzma,argparse,json

ROOT="AegisOmega.seven_sixths_riemannHypothesis"
ARITH="AegisOmega.Discrete.Lift.sixth_cost"
CONS="AegisOmega.Discrete.Lift.prime_bound_dense"
BASE="AegisOmega.riemannHypothesis"
HASHES={
  "DeltaEdges.jsonl": "baa0ad01c3f3bc363e1c09c996ee6b9fdb7d4cfa66b3a315c0555b9cd4623680",
  "AegisSixthDelta.owners.tsv": "51bbc921a13d2a6c4e6eaa31e55768314276bee6dcf81f8d8f3d15b85b14b3fd",
  "AegisSixthDelta.edges.tsv": "6000117a1532c21ca300b79cc94fa686197b3d61410128e58c780c4b3e509b05",
  "AegisSixthDelta.removed.tsv": "7af90bbbd0ec92a4fef15398ba841f313fd6c773810834f089b94027841a0054",
  "AegisSixthDelta.changed.tsv": "eaafa73319cd585642b4c9dd600847381a9f8727e707bcb61ae825257e810012"
}

def require(b,msg):
    if not b:raise SystemExit("STOP "+msg)

def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("graph",type=P,help="AEGIS-1912-Scope.tsv.xz")
    ap.add_argument("folder",type=P,help="directory containing delta and DeltaEdges.jsonl")
    ap.add_argument("--goal",default=ROOT)
    ap.add_argument("--ask",action="append",default=[])
    ap.add_argument("--path",action="store_true")
    ap.add_argument("--export",type=P,help="new text file for the external interface")
    a=ap.parse_args()
    d=a.folder
    for k,v in HASHES.items():require(digest(d/k)==v,k)
    require(digest(a.graph)=="80f15df123082b021b583ab7eed86146c6d061dd8e5a42417d6aa639e0b67cd3","wrong base graph")
    removed={r.rstrip("\n").split("\t")[1] for r in (d/"AegisSixthDelta.removed.tsv").open()}
    require(BASE in removed and len(removed)==268,"unexpected exclusions")
    changed=[l.rstrip("\n").split("\t") for l in (d/"AegisSixthDelta.changed.tsv").open()]
    changes={c[2] for c in changed}
    require(len(changed)==len(changes)==76 and sum(r[0]=="DIRECT" for r in changed)==18,"changed list")
    require(changes<=removed and BASE not in changes,"illegal name reuse")
    names=[];ids={};rows=[]
    with lzma.open(a.graph,"rt") as f:
        for r in f:
            n,*links=r.rstrip("\n").split("\t")
            require(len(links)==3 and n not in ids,"invalid graph")
            names.append(n)
            if n in removed:rows.append(None); continue
            ids[n]=len(rows)
            rows.append(tuple(array("I",map(int,v.split(","))) if v else () for v in links))
    require(len(names)==218431 and len(ids)==218163,"wrong base size")
    gone={i for i,row in enumerate(rows) if row is None}
    require(all(i<218431 and i not in gone for row in rows if row for s in row for i in s),"base links to removed node")
    new=[json.loads(l) for l in (d/"DeltaEdges.jsonl").open()]
    for n,*links in new:
        require(len(links)==3 and n not in ids and (n not in removed or n in changes),"illegal new name")
        ids[n]=len(names);names.append(n)
    for n,*links in new:rows.append(tuple(array("I",map(ids.__getitem__,v)) for v in links))
    require((removed&ids.keys())==changes,"wrong overlap")
    own={}
    for line in (d/"AegisSixthDelta.owners.tsv").open():
        m,k,n=line.rstrip("\n").split("\t")
        require(n in ids and ids[n] not in own,"ambiguous owner")
        own[ids[n]]=(m,k)
    require(len(ids)==len(own)==218424 and len(new)==261,"wrong coverage")
    ax=sorted(names[i] for i,(m,k) in own.items() if k=="axiom")
    require(ax==['Classical.choice','Quot.sound','propext'],"unexpected axiom")
    local={i for i,(m,k) in own.items() if m.startswith("Aegis")}
    ext={i for i,(m,k) in own.items() if m.startswith(("Lib.","New."))}
    edges={(i,j) for i in local for s in rows[i] for j in s}
    ref=set()
    for line in (d/"AegisSixthDelta.edges.tsv").open():
        m,n,t,v=line.rstrip("\n").split("\t");i,j=ids[n],ids[v]
        require((m,t)==(own[i][0],own[j][0]),"bad edge owner")
        ref.add((i,j))
    require(ref==edges,"edge mismatch")
    inputs={j for i,j in edges if j in ext}
    def walk(roots):
        path=dict.fromkeys(roots);q=deque(path)
        while q:
            v=q.popleft()
            for edge,s in zip(("TYPE","BODY","STRUCTURAL"),rows[v]):
                for w in s:
                    if w not in path:path[w]=(v,edge);q.append(w)
        return path
    external=walk(inputs); target=ids["RiemannHypothesis"]
    require(ext<=external.keys() and not local&external.keys() and target not in external,"external feedback")
    paths=walk([ids[ROOT]])
    require(paths.keys()==own.keys(),"unreachable")
    require({names[i] for i in own if any(target in s for s in rows[i])}==
        {ROOT,"AegisOmega.Discrete.Lift.rh_of_samples"},"unexpected RH reference")
    print("CHANGED",len(changes),"DIRECT",18)
    print("CLOSURE",len(paths),"ADDED",len(new),"REMOVED",len(gone),"AXIOMS",ax)
    print("LOCAL",len(local),"LOCAL_EDGES",len(ref),"LIB_NEW",len(ext),"DIRECT_INPUTS",len(inputs),
          "EXTERNAL_DEPS",len(external),"EXTERNAL_LOCAL_OVERLAP",len(local&external.keys()),"EXTERNAL_RH",target in external)
    for k,count in ((ARITH,217263),(CONS,217949)):
        r=walk([ids[k]])
        require(target not in r and len(r)==count,"arithmetic closure")
        print("CHECK",k,"count",len(r),"uses_RH",target in r)
    # On a modified graph in memory, an extra reference must be detected.
    i=min(inputs)
    saved=rows[i];rows[i]=(*saved[:2],(target,))
    require(target in walk(inputs),"failed negative control")
    rows[i]=saved
    print("CONTROL injected_external_RH_detected=true")
    if a.export:
        import collections
        src=collections.defaultdict(set)
        for i,j in edges:
            if j in inputs:src[j].add(names[i])
        with a.export.open("x") as f:
            print("module","kind","constant","local_users",sep="\t",file=f)
            for i in sorted(inputs,key=lambda i:(own[i],names[i])):
                print(*own[i],names[i]," | ".join(sorted(src[i])),sep="\t",file=f)
    require(a.goal in ids,"unknown goal")
    if a.goal!=ROOT:paths=walk([ids[a.goal]])
    print("GOAL",a.goal,"REACHED",len(paths))
    for nm in a.ask:
        if nm not in ids:print("OUTSIDE_SLICE",nm);continue
        u=ids[nm]
        if u not in paths:print("NO_PATH",nm);continue
        route=[]
        while paths[u] is not None:
            dest=names[u];u,tag=paths[u];route.append((tag,dest))
        print("FOUND",nm,"LENGTH",len(route))
        if a.path:
            print(a.goal)
            for tag,dest in reversed(route):print("  --"+tag+"--> "+dest)

if __name__=="__main__":main()
