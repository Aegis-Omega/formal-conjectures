# Q20 · Fixed on the classical problem statement

## What was checked

This record describes a local source build for the port in this tree.
It records the dependencies used by the problem file. A workflow run has its own commit and job identifiers.

| Input | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.33.1` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Problem file SHA-256 | `29212cbcbf59b65ef353f72ab07173d54879183af25f9a0695f136adff575c49` |
| Unmodified target gate SHA-256 | `524a3baaf4bdcace97e018f2c0f2c87d23f74f64063210a92428cb7960f5566d` |
| Import tree object `FormalConjecturesUtil/AegisQ20` | `5b29f31f4612344b698a1ae900c5fdce2f40ca62` |
| Fixed port modules, `lean --trust=0` | 854 |
| Support modules in the local build | 240 |
| Constants in the comparison with Mathlib's statement | 52533 |
| Differences in that comparison | 0 |
| Constants reached from the problem theorem | 218590 |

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
