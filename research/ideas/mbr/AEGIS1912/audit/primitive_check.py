"""Secondary audit. Compare the text of the primitive statement at the frozen
formal-conjectures commit, then run the same proof traversal as for the strip.
Use the pinned compiler and LEAN_PATH pointing at the verified build.
"""
from pathlib import Path as P
from hashlib import sha256
import sys,subprocess
kit,base,out=[P(v).resolve() for v in sys.argv[1:]]
def check(b,s):
    if not b:raise SystemExit("STOP "+s)
def git(*args):
    return subprocess.check_output(["git","-C",str(base),*args])
def digest(f):
    return sha256(f.read_bytes()).hexdigest()
s="29d66c658a085b48c63eff21f489d12b32efb1f9:FormalConjectures/Millennium/RiemannHypothesis.lean"
blob=git("rev-parse",s).decode().strip()
check(blob=="5b1dcd5c46ab4a5f449d7d4a5c5ddce7c89c3542","GRH blob")
lines=git("show",s).decode().splitlines()
source=kit/"extensions"/"AegisPrimitiveV1.lean"
print("REFERENCE",blob,"SOURCE",digest(source),flush=True)
for first,last in [(74,77),(83,86)]:
    segment="\n".join(lines[first-1:last])
    check(source.read_text().count(segment)==1,"statement")
    print("MATCHED",first,last,flush=True)
driver=kit/"tests/Trace.lean"
check(digest(driver)=="631ff9ddde9ef36aff593df2e270bd77275acc810dad00de892bc1410fe5ef3b","trace")
trace=driver.read_text().replace("AegisDenseComparisonV1","AegisPrimitiveV1")
trace=trace.replace("AegisOmega.dirichlet_strip","AegisOmega.Primitive.generalized_riemann_hypothesis")
trace=trace.replace("CharacterAudit","PrimitiveAudit").replace("STRIP_CHECK","PRIMITIVE_CHECK")
trace=trace.replace('    IO.println "PRIMITIVE_CHECK',"""    unless constants.contains `AegisOmega.dirichlet_strip &&
        constants.contains `AegisOmega.Primitive.trivialZeros do
      throw <| IO.userError "missing strip or local definition of trivial zeros"
    IO.println "PRIMITIVE_CHECK""")
out.mkdir(exist_ok=False)
test=out/"Primitive.lean"
test.write_text(trace)
cmd=["lean","--trust=0","-j1","--tstack=65536","-DwarningAsError=true","--run","Primitive.lean","characters"]
print("DRIVER",digest(test),*cmd,flush=True)
r=subprocess.run(cmd,cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(r.stdout.decode(),end="")
print("RC="+str(r.returncode))
check(r.returncode==0 and b"PRIMITIVE_CHECK local_rh_theorem_absent=true rh_definition_not_reached=true" in r.stdout,"audit")
