"""Regenerate or compare the lineage for the supplied files using AEGIS's own chain."""
from pathlib import Path
import dataclasses,importlib.util,copy,hashlib,json,sys
here=Path(__file__).resolve().parent
out=here.parent
src=Path(sys.argv[1]).resolve()
def digest(p):
    with p.open("rb") as fp:
        return hashlib.file_digest(fp,"sha256").hexdigest()
def check(x,reason):
    if not x:raise SystemExit("STOP "+reason)
check(digest(src)=="014d7d165080f33b5ccb503ea138c0dc7c1215422ac5063a987af3068f9158ac","chain source")
sys.dont_write_bytecode=True
spec=importlib.util.spec_from_file_location("original_aegis_lineage",src)
chain=importlib.util.module_from_spec(spec)
sys.modules[spec.name]=chain
spec.loader.exec_module(chain)
flow=chain.LineageChain()
audit=here/"audit"
def step(n,files,**extra):
    flow.append(n,dict(**extra,files={str(f.relative_to(out)):digest(f) for f in files}))
parent="20ecb85c400f0467e19be1fdb261925180771b9f"
previous="3d5b47c8ca1c5dbb961631e5f9676cc50afea316c5993e963b1ad6ee5a083b04"
manifest=out/"dense/SHA256SUMS"
check(digest(manifest)==previous,"unexpected parent manifest")
prior=out/"dense/LINEAGE.json"
check(digest(prior)=="94f5fcb03761ba7a23d642ff3088e4f2028c73e99f02aea9ee89d871ee2556a7","prior lineage")
proof=here/"proof"
root=proof/"AegisSplitRiemannV1.lean"
rows=[line.split("\t") for line in (here/"OBJECTS.tsv").read_text().splitlines()[1:]]
check(len(rows)==18 and len({r[2] for r in rows})==18,"object count")
files=sorted(proof.glob("*.lean"))
check({f.stem:digest(f) for f in files}=={r[2]:r[4] for r in rows if r[0]=='new'},"source mismatch")
for r in rows:
    check(digest(out.parent/r[3])==r[4],r[2])
step("PARENT",[manifest,prior],parent=parent,chain_sha256=digest(src),
     chain_base="71fb72159d26f7e2709baea738a3ae2d6ea798d9")
step("INPUTS",[here/"OBJECTS.tsv",here/"replay.py"],external=796,reused_local=34,root_new=10,comparison=2)
step("SCALES",[f for f in files if f!=root]+[here/"BOUND.md"],bound="C > 13 sqrt(22)/3, eventually in x for each P")
step("CONTROLS",[here/"trace.py",here/"DELTASplit.sha256",*sorted(audit.glob("*"))])
step("ROOT",[root],name="AegisOmega.split_riemannHypothesis",
     statement="_root_.RiemannHypothesis")
step("CHECK",[here/"KERNEL.log"],loaded=218163,unused=44,reused=218119,delta=346,closure=218465)
status=flow.certify()
check(status["is_valid"],"chain failed")
test=copy.deepcopy(flow)
test.records[4].output["statement"]="changed"
bad=test.certify()
check(not bad["is_valid"] and bad["broken_at"]=="ROOT" and bad["sequence"]==4,"control not localized")
data=dict(origin="Aegis-Omega/AEGIS-OMEGA verifiable/chain.py",**dataclasses.asdict(flow),
          status=status,negative_control=bad)
f=here/"LINEAGE.json"
if sys.argv[2:]==["--write"]:
    with f.open('x') as fp: json.dump(data,fp,ensure_ascii=False,sort_keys=True,indent=1);fp.write("\n")
else:
    check(not sys.argv[2:],"arguments")
    check(data==json.loads(f.read_bytes()),"evidence disagrees with recorded chain")
print("LineageChain OK",flow.terminal_hash(),"negative control:",bad)
