from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
import argparse
import os
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--out", type=Path)
args = parser.parse_args()
if args.jobs < 1:
    parser.error("--jobs must be positive")
out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="abjad-olean-"))
out.mkdir(parents=True, exist_ok=True)
if any(out.iterdir()):
    parser.error("--out must be an empty directory")
lib, logs = out / "oleans", out / "logs"
lib.mkdir()
logs.mkdir()
env = dict(os.environ)
env["LEAN_PATH"] = f"{lib}:{env.get('LEAN_PATH', '')}"
toolchain = subprocess.check_output(["lean", "--githash"], env=env, text=True).strip()
if toolchain != "819816b2e0a3bf405af45ae5c7af2491d8f5bee6":
    raise SystemExit(f"Unexpected Lean commit {toolchain}")
lean_bin = Path(subprocess.check_output(["lean", "--print-prefix"], env=env, text=True).strip()) / "bin"
subprocess.run(["sha256sum", "-c", "--quiet", "SHA256SUMS"], cwd=root, check=True)
deps = {}
for line in (root / "build-order.tsv").read_text().splitlines():
    name, requirements = line.split("\t")
    deps[name] = set(filter(None, requirements.split(",")))

def build(name):
    rel = Path(*name.split("."))
    target = lib / rel.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    log = logs / f"{name}.log"
    command = [lean_bin/"lean", "--trust=0", "--threads=1", "-R", root/"src",
               "-o", target, root/"src"/rel.with_suffix(".lean")]
    with log.open("w") as f:
        result = subprocess.run(command, env=env, stdout=f, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"lean RC={result.returncode} {name}\n{log.read_text()}")
    return name

print(f"Output {out}", flush=True)
ready = set()
running = {}
with ThreadPoolExecutor(max_workers=args.jobs) as pool:
    while len(ready) < len(deps):
        for name, required in deps.items():
            if len(running) == args.jobs:
                break
            if name not in ready and name not in running and required <= ready:
                running[name] = pool.submit(build, name)
        if not running:
            raise RuntimeError("No buildable module remains")
        done, _ = wait(running.values(), return_when=FIRST_COMPLETED)
        for future in done:
            name = future.result()
            del running[name]
            ready.add(name)
            print(f"lean RC=0 {name} [{len(ready)}/{len(deps)}]", flush=True)

for mod in ("RHAbjadSignedSchurAssemblyV1", "RHAbjadIndependentTriadicV1"):
    print((logs / f"{mod}.log").read_text(), end="", flush=True)
    rc = subprocess.call([lean_bin/"leanchecker", mod], env=env)
    print(f"leanchecker RC={rc} {mod}", flush=True)
    if rc:
        raise SystemExit(rc)
