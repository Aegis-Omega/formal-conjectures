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
parent="1faee9c53210e03c8f256997b5c859c35965bcb4"
previous="d98c627bcde3aa3ddbb342c26ba188f987db08b8e440ddfb846c9315f1a07994"
manifest=out/"SHA256SUMS"
if manifest.exists():check(digest(manifest)==previous,"unexpected parent manifest")
proof=here/"proof"
root=proof/"AegisSixthRiemannV1.lean"
rows=[line.split("\t") for line in (here/"OBJECTS.tsv").read_text().splitlines()[1:]]
check(len(rows)==46 and len({r[1] for r in rows})==46,"object count")
files=sorted(proof.glob("*.lean"))
check({f.stem:digest(f) for f in files}=={r[1]:r[3] for r in rows if r[2]=='-'},"source mismatch")
step("PARENT",[],manifest=previous,parent=parent,chain_sha256=digest(src),
     chain_base="71fb72159d26f7e2709baea738a3ae2d6ea798d9")
step("INPUTS",[here/"OBJECTS.tsv",here/"replay.py",here/"PORT.patch",here/"LOCAL.patch"],
     external=796,rebuilt_external=14,local=29,supplement=3)
step("COMPARISON",[f for f in files if f!=root]+[here/"BOUND.md"],bound="mT <= 275 f a L^(7/6)")
step("CONTROLS",[here/"tpath.py",here/"DELTAVII.sha256",*sorted(audit.glob("*"))])
step("ROOT",[root],name="AegisOmega.seven_sixths_riemannHypothesis",
     statement="_root_.RiemannHypothesis")
step("CHECK",[here/"KERNEL.log"],reused=218163,removed=268,delta=261,closure=218424)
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
