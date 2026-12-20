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
parent="a5179d7e24df0d5cbda4f5f9e0e039fb3cb48e32"
previous="e071251d5cf0940a121146a32f73521181ee6f5a9a7a41d5bf4ace781ce93a13"
old=out/"AEGIS1912"
for f in (old/"SHA256SUMS",):
    if f.exists():check(digest(f)==previous,"unexpected parent manifest")
rows=[line.split("\t") for line in (here/"OBJECTS.tsv").read_text().splitlines()[1:]]
check(len(rows)==25 and len({r[1] for r in rows})==25,"object count")
files=[out/(r[1]+".lean") for r in rows]
for f,r in zip(files,rows):
    if f.exists() or r[0]!="core": check(digest(f)==r[2],"input "+f.name)
step("PARENT",[],manifest=previous,parent=parent,chain_sha256=digest(src),
     chain_base="71fb72159d26f7e2709baea738a3ae2d6ea798d9")
step("INPUTS",[here/"OBJECTS.tsv",here/"replay_q.py"],core=5,extra=20,external=796)
step("COMPARISON",files[5:-1]+[here/"BOUND.md"],bound="mT <= 995 f a L^2")
step("CONTROLS",[audit/"UseQuadratic.log",audit/"Scope.log",audit/"BindQ-v0.log"])
step("ROOT",[files[-1],here/"CHECKED.log"],name="AegisOmega.quadratic_riemannHypothesis",
     statement="_root_.RiemannHypothesis")
step("CHECK",[here/"KERNEL.log",*sorted(audit.glob("*"))])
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
