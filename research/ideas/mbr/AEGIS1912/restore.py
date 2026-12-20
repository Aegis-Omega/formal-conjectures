"""Offline replay of the indicated arithmetic dependency cut and the AEGIS files.
The first argument is the local, pinned upstream source archive. No download, push or lake update.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import tarfile

def check(test, message):
    if not test:
        raise SystemExit("STOP " + str(message))

def sha(data):
    return hashlib.sha256(data).hexdigest()

def run(args, cwd, env, logfile=None, rc=0):
    print(*args, flush=True)
    if logfile is None:
        return subprocess.check_output(args, cwd=cwd, env=env).decode().strip()
    with logfile.open("w") as f:
        print(*args, file=f, flush=True)
        res = subprocess.run(args, cwd=cwd, env=env, stdout=f, stderr=subprocess.STDOUT)
        print("RC=" + str(res.returncode), file=f)
    check(res.returncode == rc, logfile)

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tarball", type=Path)
    cli.add_argument("work", type=Path)
    cli.add_argument("--execute", action="store_true", help="Also compile and check. Requires the pinned checkout and binaries.")
    cli.add_argument("--resume", action="store_true", help="Continue your own interrupted --execute, only with identical inputs.")
    cli.add_argument("--checkout", type=Path, help="Separate checkout containing the pinned .lake/packages")
    args = cli.parse_args()
    os.umask(0o077)
    here = Path(__file__).resolve().parent
    base = args.checkout.resolve() if args.checkout else here.parents[3]
    pins = json.loads((here/"PINS.json").read_text())
    work = args.work.resolve()
    if args.resume:
        check(args.execute and (work/"context.json").is_file(), "resume needs an earlier --execute in this directory")
    else:
        check(not work.exists() or (work.is_dir() and not list(work.iterdir())), "use a fresh empty work directory")
    check(sha(args.tarball.read_bytes()) in (pins["sha256"], pins["subset_sha256"]), "source archive")
    check(sha((here/"port.patch").read_bytes()) == pins["port_patch_sha256"], "patch")
    exporter=(here/"tests/Pieces.lean.in").read_bytes()
    check(sha(exporter)==pins["terminal_parts"],"terminal serializer")
    template=(here/"tests/Trace.lean").read_text()
    start=template.index("private def expose")
    stop=template.index("private def allowed")
    terminal=(template[:start]+exporter.decode()+template[stop:]).replace(
        "expose out out.toName cis","expose env out out.toName cis")
    check(sha(terminal.encode())==pins["generated_terminal"],"generated checker")
    for local, expected in pins["sources"].items():
        path = here.parent/local
        check(path.is_relative_to(here.parent) and ".." not in path.parts, "source path")
        check(sha(path.read_bytes()) == expected, local)
    work.mkdir(parents=True, exist_ok=True)
    src, obj, logs = (work/k for k in ("src", "obj", "logs"))
    for path in (src, obj, logs):
        path.mkdir(exist_ok=args.resume)
    manifest = {}
    for row in (here/"PORTS.sha256.tsv").read_text().splitlines():
        name, upstream, ported, _ = row.split("\t")
        check(re.fullmatch(r"(New|Lib)/[A-Za-z0-9_/]+\.lean", name) and name not in manifest, name)
        manifest[name] = (upstream, ported)
    if not args.resume:
        with tarfile.open(args.tarball, "r|*") as bundle:
            prefix = "grh-lean-" + pins["archive"].split("/")[-1] + "/grh/src/"
            read = set()
            for member in bundle:
                name = member.name.removeprefix(prefix)
                if not member.name.startswith(prefix) or name not in manifest:
                    continue
                check(member.isfile() and name not in read, name)
                read.add(name)
                b = bundle.extractfile(member).read()
                check(sha(b) == manifest[name][0], name)
                path = src/name
                path.parent.mkdir(exist_ok=True, parents=True)
                path.write_bytes(b)
        check(read == set(manifest), "archive coverage")
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(("GIT_", "LEAN_", "LAKE_")):
            del env[key]
    env.update(GIT_CEILING_DIRECTORIES=str(work), GIT_NO_LAZY_FETCH="1", LEAN_NUM_THREADS="1")
    local = pins["proof"] + pins["tests"] + pins["extensions"]
    if not args.resume:
        run(["git","apply","--whitespace=nowarn",str(here/"port.patch")], src, env)
    else:
        for m in local:
            staged = src/(m+".lean")
            if staged.exists():
                d = here.parent if m in pins["proof"] else here/("tests" if m in pins["tests"] else "extensions")
                check(staged.read_bytes() == (d/staged.name).read_bytes(), m)
    names = {p.relative_to(src).as_posix() for p in src.rglob("*.lean")}
    check(set(manifest) <= names <= set(manifest) | {m+".lean" for m in local}, "patch file selection")
    for name, (_, port) in manifest.items():
        check(sha((src/name).read_bytes()) == port, name)
    order = []
    def visit(m):
        if m in order or m.startswith("Mathlib"):
            return
        name = m.replace(".", "/") + ".lean"
        check(name in manifest, "unexpected dependency " + name)
        for dep in re.findall(r"^import\s+(\S+)", (src/name).read_text(), re.M):
            visit(dep)
        order.append(m)
    for root in pins["roots"]:
        visit(root)
    check(len(order) == len(manifest), "coverage")
    print("PORTS_OK", len(order))
    if not args.execute and not args.checkout:
        return
    check(run(["lean","--version"], src, env) == pins["lean"], "compiler pin")
    for f in ("lean-toolchain", "lake-manifest.json"):
        check(sha((base/f).read_bytes()) == pins[f], f)
    ml = base/".lake/packages/mathlib"
    check(sha((ml/pins["target"]["file"]).read_bytes()) == pins["target"]["sha256"], "Mathlib target")
    libs = []
    check(set(pins["search_order"]) == set(pins["packages"]), "search path")
    for pkg in pins["search_order"]:
        rev = pins["packages"][pkg]
        directory = base/".lake/packages"/pkg
        check(run(["git","rev-parse","HEAD"], directory, env) == rev, pkg)
        lib = directory/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    print("PINS_OK", pins["lean"], pins["packages"]["mathlib"])
    if not args.execute:
        return
    low, high = resource.getrlimit(resource.RLIMIT_STACK)
    if 0 <= low < 2**28:
        check(high < 0 or high >= 2**28, "increase stack hard limit to 256 MiB")
        resource.setrlimit(resource.RLIMIT_STACK, (2**28, high))
    env["LEAN_PATH"] = os.pathsep.join([str(obj)] + libs)
    env["TMPDIR"] = str(work)
    # A resume receipt is a local optimization, never a substitute for a fresh replay.
    def digest(path):
        h = hashlib.sha256()
        with path.open("rb") as stream:
            for b in iter(lambda: stream.read(2**20), b""):
                h.update(b)
        return h.hexdigest()
    system = Path(run(["lean","--print-prefix"], src, env))
    context = {"tool": digest(Path(__file__)), "pins": digest(here/"PINS.json"),
               "files": digest(here/"PORTS.sha256.tsv"), "work": str(work)}
    for name in ("lean","leanchecker"):
        binary = system/"bin"/name
        check(digest(binary) == pins["bin_sha256"][name], name+" on pinned Linux toolchain")
        context[name] = digest(binary)
    env["PATH"] = str(system/"bin") + os.pathsep + env["PATH"]
    for name, expected in pins["shared_sha256"].items():
        check(digest(system/"lib/lean"/name) == expected, "toolchain " + name)
    for lib in [system/"lib/lean", *map(Path,libs)]:
        units = {str(p.relative_to(lib)): digest(p) for p in lib.rglob("*")
                 if p.is_file() and (".olean" in p.name or p.suffix in (".so",".dylib"))}
        context[str(lib)] = sha(json.dumps(units, sort_keys=True).encode())
    origin = work/"context.json"
    if args.resume:
        check(context == json.loads(origin.read_text()), "build context changed")
    else:
        origin.write_text(json.dumps(context, sort_keys=True))
    expected = {str(Path(*m.split(".")).with_suffix(".olean")) for m in order+local}
    check({str(f.relative_to(obj)) for f in obj.rglob("*") if f.is_file()} <= expected, "unlisted output")
    def step(log, command, directory, environment, outputs=(), code=0):
        receipt = log.with_suffix(".done.json")
        def facts():
            return [digest(log)] + [digest(p) for p in outputs]
        if args.resume and receipt.is_file():
            check(facts() == json.loads(receipt.read_text()), "resume mismatch " + str(log))
            print("REUSED", log.name, flush=True)
            return
        run(command, directory, environment, log, code)
        receipt.write_text(json.dumps(facts()))
    cmd = pins["proof_flags"]
    for m in order + local:
        path = Path(*m.split("."))
        if m in local:
            d = here.parent if m in pins["proof"] else here/("tests" if m in pins["tests"] else "extensions")
            shutil.copyfile(d/(m+".lean"), src/(m+".lean"))
        flags = cmd if m in local else pins["dependency_flags"]
        out = obj/path.with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        step(logs/(m+".log"), flags+["-o", str(out), str(path.with_suffix(".lean"))], src, env, [out])
        module_log = logs/(m+".check.log")
        step(module_log, ["leanchecker","-v",m], src, env)
        check(("replaying " + m) in module_log.read_text().splitlines(), "expected module " + m)
    root_log = (logs/"AegisRiemannV1.log").read_text()
    ax = re.search(r"'AegisOmega.riemannHypothesis' depends on axioms: \[([^\]]*)\]", root_log)
    check(ax and set(ax.group(1).replace(",", " ").split()) == {"propext", "Classical.choice", "Quot.sound"}, "axioms")
    step(logs/"Types.log", cmd+[str(here/"tests/Types.lean")], src, env)
    isolated = work/"isolated"
    isolated.mkdir(exist_ok=args.resume)
    target = isolated/"AegisRHClosure.olean"
    parts=[isolated/("AegisRHPiece"+str(i)+".olean") for i in range(32)]
    exporter=isolated/"Terminal.lean"
    exporter.write_text(terminal)
    check(digest(exporter)==pins["generated_terminal"],"terminal serializer")
    for mode, marker in [("negative","TYPE_REJECTED"), ("terminal","parts=32 external_imports=0 mismatches=0"),
                         ("characters","rh_definition_not_reached=true")]:
        log = logs/(mode+".log")
        tool=exporter if mode=="terminal" else here/"tests/Trace.lean"
        step(log, cmd+["--run", str(tool), mode], isolated, env,
             [target,*parts] if mode=="terminal" else [], 1 if mode=="negative" else 0)
        check(marker in log.read_text(), mode)
    manifests=[target,*parts,*[isolated/("AegisRHClosure."+f) for f in ("owners.tsv","edges.tsv","imports.txt")]]
    check(set(isolated.glob("*.olean"))==set([target,*parts]),"extra or missing pieces")
    marker="".join(digest(p)+"  "+p.name+"\n" for p in manifests)
    (logs/"SLICE.sha256").write_text(marker)
    step(logs/"Bind.log", cmd+["--run",str(here/"tests/Bind.lean"),str(target)],
         isolated, dict(env, LEAN_PATH=os.pathsep.join(libs)))
    check("terminal_type_exact=true" in (logs/"Bind.log").read_text(), "Mathlib binding")
    step(logs/"fresh.log", ["leanchecker","-v","--fresh","AegisRHClosure"], isolated,
         dict(env, LEAN_PATH=str(isolated)))
    check("replaying AegisRHClosure with --fresh" in (logs/"fresh.log").read_text(), "root replay")
    check("".join(digest(p)+"  "+p.name+"\n" for p in manifests)==marker,"slice changed")
    print("REPLAY_OK")
if __name__ == "__main__":
    main()
