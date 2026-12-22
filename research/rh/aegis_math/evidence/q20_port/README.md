# Q20 · Fixed on the classical problem statement

## What was checked

This record describes a local source build for the port in this tree.
It records the dependencies used by the problem file. A workflow run has its own commit and job identifiers.

| Input | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Problem file SHA-256 | `06999c933cb174804eb337484490e34b2913c5df7583504f19f558653250dc65` |
| Unmodified target gate SHA-256 | `79a67d4948f3823907dd630aacce33606b430aab98efd6a43418e8f5a58950c4` |
| Import tree object `FormalConjecturesUtil/AegisQ20` | `89dcf4b153c38b8f05fb7b6cf59c821e4b91e5fd` |
| Fixed port modules, `lean --trust=0` | 854 |
| Support modules in the local build | 287 |
| Constants in the comparison with Mathlib's statement | 52601 |
| Differences in that comparison | 0 |
| Constants reached from the problem theorem | 219774 |

`RiemannHypothesis.riemannHypothesis` calls `AegisOmega.fixed_riemannHypothesis`.
The latter applies the mesh theorem to the signed arithmetic bound. The
[dependency check](bind/official.log) records the actual nodes reached from the problem theorem.
It checks the definition and transitive dependencies of `_root_.RiemannHypothesis` against a separate
Mathlib import. It also rejects a dependency on that proposition inside the arithmetic estimate,
checks the owners of the declarations and restricts the allowed axioms to
`propext`, `Classical.choice` and `Quot.sound`.

The [module list](proof.tsv) records source hashes, pre-port SHA-256 hashes, Git blob IDs,
local log and object hashes, the digest of the output parts, the transitive source digest, exit
codes and direct parent modules. Byte hashes of build outputs can depend on paths and flags.
The exact compiler settings are in [context.json](context.json) and [opts](opts).
[exit.tsv](exit.tsv) lists the return codes of the problem-file checks.
[Target audit](target-type-axioms.log) · [Checker](target-checker.log) · [Gate](receipt.json).

The target check used `leanchecker -v` for the problem module with its local imports.
It trusts the pinned Lean and Mathlib build. It did not use `--fresh` on this port.
The [earlier Q20 record](https://github.com/Aegis-Omega/formal-conjectures/blob/2901a057848efb57dd0b10540d15532a15ee4d6a/research/rh/aegis_math/evidence/q20_codex/README.md) describes a separate source and replay context.
This build uses the method of Alpöge and collaborators through the Anthropic edition.
See [the import tree](../../../../../FormalConjecturesUtil/AegisQ20/README.md) for source credits.
The verification applies only to the classical declaration. The two separate GRH and ERH
placeholders in the problem file are outside its dependency graph.

The local audit observer is the type and owner check from the #104 gate with one
module docstring added after the imports. This satisfies the local strict documentation
linter. The first observer invocation on 4.33.1 exited 1 for the missing docstring.
The observer with the comment then passed against the same compiled target.
The gate scripts are unchanged. The input file for this check is [here](TargetAudit.lean.in).

The direct and replay jobs keep the original checks. Their time limit now covers the imported source build.

The cofinal job uses its existing Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 pins.
Its legacy utility inputs are checked separately from the Q20 source tree. A hash-bound patch builds
the 4.33.1 support variant in a disposable directory. The target file stays byte-identical to the
4.34.1 one. See [cofinal](cofinal/bind/official.log) for the local proof check against 52533 statement
constants, with 218590 reachable constants. Its supporting source baseline is
6a74b2ec93ffb200a8b7d6182b88064d1170dcd3 for FormalConjecturesForMathlib. The standard gate and
project build use 4.34.1. The closure resolver now reads the module name after `import all`.

## Independent reproduction

Use Linux and the checkout's own `lean-toolchain`, `lake-manifest.json` and package cache.
From the root of the checkout, use the following commands if an independent build is needed.
Use one fresh temporary directory for the reference and the audit.

```bash
set -euo pipefail
p=research/rh/aegis_math/evidence/q20_port
(cd "$p" && sha256sum --check --quiet SHA256SUMS)
sha256sum --check "$p/inputs.sha256"
lake --wfail build FormalConjectures.Millennium.RiemannHypothesis
lake env leanchecker -v FormalConjectures.Millennium.RiemannHypothesis
out=$(mktemp -d)
cp "$p/TargetAudit.lean.in" "$out/TargetAudit.lean"
lake env lean --trust=0 -DwarningAsError=true "$out/TargetAudit.lean"
cp "$p/BindTarget.lean.in" "$out/BindTarget.lean"
export LEAN_PATH=$(lake env printenv LEAN_PATH)
export LEAN_SYSROOT=$(lean --print-prefix)
# Resolve relative search paths at the project root before changing directories.
export LEAN_PATH=$(python3 -c 'import os; print(os.pathsep.join(map(os.path.abspath,os.environ["LEAN_PATH"].split(os.pathsep))))')
cd "$out"
"$LEAN_SYSROOT/bin/lean" --trust=0 -j1 --tstack=400000 -DwarningAsError=true -c BindTarget.c BindTarget.lean
"$LEAN_SYSROOT/bin/leanc" -leanshared -O3 -DNDEBUG -Wl,--threads=1 \
  -Wl,-rpath,"$LEAN_SYSROOT/lib/lean" BindTarget.c -lInit_shared -lleanshared_2 -lleanshared_1 -lleanshared -o BindTarget
./BindTarget reference
./BindTarget official
```

The ordinary Lake build above is convenient for checking the integration. The recorded local
build also ran the compiler directly with `--trust=0` per module, in the order in
`support.tsv` and `proof.tsv`. The audit program is an external observer of the proof graph.
Its source is supplied as a template so that the library does not import its executable.
The owner and edge files use the same one-based row numbers. For each declaration in
`proof-owners.tsv`, the corresponding line of `proof-edges.tsv` holds every direct dependency
as a row number. An empty line means that the declaration has no outgoing edges.
See [paths from the root](bind/paths.log). Graph hashes depend on traversal order.
The earlier long-format observer stopped during output. The compact observer visits the
same proof dependencies and also records the edges within a module.
