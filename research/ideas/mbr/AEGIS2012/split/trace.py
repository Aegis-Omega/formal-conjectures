"""Read the complete split-scale proof graph from the prior scope and the small delta.

Edges describe the executed proof. Their existence records usage, not necessity.
"""
from array import array
from collections import deque
from pathlib import Path as P
import hashlib,lzma,argparse,json

ROOT="AegisOmega.split_riemannHypothesis"
ARITH="AegisOmega.Discrete.Lift.sixth_cost"
CONS="AegisOmega.Discrete.Lift.split_power"
BASE="AegisOmega.riemannHypothesis"
HASHES={
  "DeltaEdges.jsonl": "f3492c389435cfc60563cc5652fa37237e3b21879888dc52e77cb23b2fad54f3",
  "AegisSplitDelta.owners.tsv": "e53f7a1094dc498ce39ac74f05dbe051da43bb7df3cbd929f7c51c2342b33bf2",
  "AegisSplitDelta.edges.tsv": "4bff2cd64bb5528748d0bd0a684b835eacec55bb6903607ae5df3baa1760eea2",
  "AegisSplitDelta.unused.tsv": "b8e7328159d68b726fd3947079409b98d3e17f517ec5c7f3593ddb0cdb9c1ea4",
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
    unused={r.rstrip("\n").split("\t")[1] for r in (d/"AegisSplitDelta.unused.tsv").open()}
    require(len(unused)==44 and unused<=ids.keys(),"unused set")
    for key in unused:rows[ids.pop(key)]=None
    gone={i for i,row in enumerate(rows) if row is None}
    require(all(i<218431 and i not in gone for row in rows if row for s in row for i in s),"base links to removed node")
    new=[json.loads(l) for l in (d/"DeltaEdges.jsonl").open()]
    for n,*links in new:
        require(len(links)==3 and n not in ids and (n not in removed or n in changes),"illegal new name")
        ids[n]=len(names);names.append(n)
    for n,*links in new:rows.append(tuple(array("I",map(ids.__getitem__,v)) for v in links))
    require((removed&ids.keys())==changes,"wrong overlap")
    own={}
    for line in (d/"AegisSplitDelta.owners.tsv").open():
        m,k,n=line.rstrip("\n").split("\t")
        require(n in ids and ids[n] not in own,"ambiguous owner")
        own[ids[n]]=(m,k)
    require(len(ids)==len(own)==218465 and len(new)==346,"wrong coverage")
    ax=sorted(names[i] for i,(m,k) in own.items() if k=="axiom")
    require(ax==['Classical.choice','Quot.sound','propext'],"unexpected axiom")
    local={i for i,(m,k) in own.items() if m.startswith("Aegis")}
    ext={i for i,(m,k) in own.items() if m.startswith(("Lib.","New."))}
    edges={(i,j) for i in local for s in rows[i] for j in s}
    ref=set()
    for line in (d/"AegisSplitDelta.edges.tsv").open():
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
    print("CLOSURE",len(paths),"ADDED",len(new),"BASE_EXCLUDED",len(removed),"UNUSED",len(unused),"AXIOMS",ax)
    print("LOCAL",len(local),"LOCAL_EDGES",len(ref),"LIB_NEW",len(ext),"DIRECT_INPUTS",len(inputs),
          "EXTERNAL_DEPS",len(external),"EXTERNAL_LOCAL_OVERLAP",len(local&external.keys()),"EXTERNAL_RH",target in external)
    for k,count in ((ARITH,217263),(CONS,217994)):
        r=walk([ids[k]])
        require(target not in r and len(r)==count,"arithmetic closure")
        print("CHECK",k,"count",len(r),"uses_RH",target in r)
    # On a modified graph in memory, an extra reference must be detected.
    i=min(inputs)
    saved=rows[i];rows[i]=(*saved[:2],(target,))
    require(target in walk(inputs),"failed negative control")
    rows[i]=saved
    print("CONTROL injected_external_RH_detected=true")
    for name in ("AegisOmega.seven_sixths_riemannHypothesis","AegisOmega.riemannHypothesis",
          "AegisOmega.quadratic_riemannHypothesis","New.Parameters.IsLargeScale"):
        require(name not in ids, name)
    print("CONTROL three_prior_terminals_and_old_scale_absent=true")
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
