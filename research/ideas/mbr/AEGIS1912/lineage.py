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
p=json.loads((here/"PINS.json").read_text())
def step(n,files,**extra):
    flow.append(n,dict(**extra,files={str(f.relative_to(out)):digest(f) for f in files}))
step("BASE",[here/"PINS.json",here/"PORTS.sha256.tsv",here/"port.patch",here/"restore.py"],
     base=p["base"],checkpoint=p["checkpoint"],module_hash=p["subset_sha256"],lean=p["lean"],
     chain_sha256=digest(src),chain_base="71fb72159d26f7e2709baea738a3ae2d6ea798d9")
step("INPUTS",[here/"MODULES.tsv",here/"upstream"/"ATTRIBUTION.md"],input_count=796)
step("PRICE",[out/(m+".lean") for m in p["proof"][:-1]])
step("CONTROLS",[here/"NEGATIVE.log",*sorted((here/"tests").glob("*"))])
step("ROOT",[out/(p["proof"][-1]+".lean"),here/"CHECKED.log"],name=p["root"],statement=p["goal"])
step("EXTENSIONS",[here/"extensions"/(m+".lean") for m in p["extensions"]])
step("CHECK",[here/"KERNEL.log",here/"Types.log",*sorted((here/"audit").glob("*"))])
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
