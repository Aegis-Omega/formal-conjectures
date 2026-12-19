"""Offline replay of the indicated arithmetic dependency cut and the AEGIS files.
The first argument is the local, pinned upstream source archive. No download, push or lake update.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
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
    args = cli.parse_args()
    os.umask(0o077)
    here = Path(__file__).resolve().parent
    base = here.parents[3]
    pins = json.loads((here/"PINS.json").read_text())
    work = args.work.resolve()
    check(not work.exists() or (work.is_dir() and not list(work.iterdir())), "use a fresh empty work directory")
    check(sha(args.tarball.read_bytes()) == pins["sha256"], "source archive")
    work.mkdir(parents=True, exist_ok=True)
    src, obj, logs = (work/k for k in ("src", "obj", "logs"))
    for path in (src, obj, logs):
        path.mkdir()
    manifest = {}
    for row in (here/"PORTS.sha256.tsv").read_text().splitlines():
        name, upstream, ported, _ = row.split("\t")
        check(re.fullmatch(r"(New|Lib)/[A-Za-z0-9_/]+\.lean", name) and name not in manifest, name)
        manifest[name] = (upstream, ported)
    with tarfile.open(args.tarball, "r:gz") as bundle:
        prefix = "grh-lean-" + pins["archive"].split("/")[-1] + "/grh/src/"
        for name, (orig, _) in manifest.items():
            b = bundle.extractfile(prefix + name).read()
            check(sha(b) == orig, name)
            path = src/name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(b)
    env = os.environ.copy()
    for key in list(env):
        if key.startswith(("GIT_", "LEAN_", "LAKE_")):
            del env[key]
    env.update(GIT_CEILING_DIRECTORIES=str(work), GIT_NO_LAZY_FETCH="1", LEAN_NUM_THREADS="1")
    run(["git","apply","--whitespace=nowarn",str(here/"port.patch")], src, env)
    check(set(manifest)=={p.relative_to(src).as_posix() for p in src.rglob("*.lean")}, "patch file selection")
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
    if not args.execute:
        return
    check(run(["lean","--version"], src, env) == pins["lean"], "compiler pin")
    libs = []
    for pkg, rev in pins["packages"].items():
        directory = base/".lake/packages"/pkg
        check(run(["git","rev-parse","HEAD"], directory, env) == rev, pkg)
        lib = directory/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
    env["LEAN_PATH"] = os.pathsep.join([str(obj)] + libs)
    for m in order + pins["proof"] + pins["tests"]:
        path = Path(*m.split("."))
        if m in pins["proof"] + pins["tests"]:
            original = here.parent if m in pins["proof"] else here/"tests"
            shutil.copyfile(original/path.with_suffix(".lean"), src/path.with_suffix(".lean"))
            cmd = ["lean","--trust=0","-j1","--tstack=65536","-DwarningAsError=true"]
        else:
            cmd = pins["dependency_flags"]
        out = obj/path.with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        run(cmd+["-o", str(out), str(path.with_suffix(".lean"))], src, env, logs/(m+".log"))
        run(["leanchecker","-v",m], src, env, logs/(m+".check.log"))
    for mode in (["negative","terminal"] if "AegisRiemannV1" in pins["proof"] else ["negative"]):
        log = logs/(mode+".log")
        run(cmd+["--run",str(here/"tests/Trace.lean"),mode], src, env, log, 1 if mode=="negative" else 0)
        check(("TYPE_REJECTED" if mode=="negative" else "imports=0 mismatches=0") in log.read_text(), mode)
        if mode == "terminal":
            isolated = work/"isolated"
            isolated.mkdir()
            (src/"AegisRHClosure.olean").rename(isolated/"AegisRHClosure.olean")
            run(["leanchecker","-v","--fresh","AegisRHClosure"], isolated,
                dict(env, LEAN_PATH=str(isolated)), logs/"fresh.log")
    print("REPLAY_OK")
if __name__ == "__main__":
    main()
