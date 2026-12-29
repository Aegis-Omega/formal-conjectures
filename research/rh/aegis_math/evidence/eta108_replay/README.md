# ETA108-02: kernel replay of `AEGIS-Bagua-Eta108-Artin-437-2812.zip`

Package: Drive `1St1thBI9oUC3q4EDiIHeVkobhuFrgpMV`, sha256 `a10cbe0e…` (ETA108-01). Replay on
2026-12-28, local, 4 cores, no CI.

## Environment

* Lean 4.37.0-rc1 `0b77e12952ad39077d80d8bd6b66d601f225c321` (elan).
* Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, `lake exe cache get` from cache.mathlib.org:
  all 9,133 `.ltar` archives match `evidence/ltar-source.sha256`.
* `python3 -I flat.py`: 45,665/45,665 objects match `evidence/objhashes`.
* TauCeti from the package's `tau-source.tar.xz` (hashes checked by `verify.py`).

## Steps

`env.sh` and `phase*.sh` run the commands of `replay.sh` in its order: `sha256sum -c`,
`verify.py`, the toolchain check, the object hashes, `compile.py` (JOBS=3), `check.py`,
`overlay.py` and the four audits with `paths.py`. Differences from `replay.sh`: `check.py` ran in
three parallel shards. After the first failure, the audits ran over the variant below
(`phaseCv.sh`), and the last three audits record differences instead of stopping (`phaseC2.sh`).

## Results as shipped

* Compilation: 2,194 of 2,215 modules have RC 0. `AegisBrauerSeriesV1` fails with
  `Unknown constant ArithmeticFunction.one_eq_delta` (`AegisBrauerSeriesV1.as-shipped.log`). The
  constant is in `Mathlib.NumberTheory.LSeries.Dirichlet`, which is not in the import closure:
  `lanes.diff` replaces the Research Lanes `import Mathlib` lines, for example the one in
  `AegisERH/Brauer.lean`, by targeted imports. The 20 modules that depend on it are not built (`modules.tsv`). They own 76 of
  the 151 audited roots.
* Objects: 2,193 of the 2,194 are byte-identical to the recorded objects. `AegisEtaSevenV1`
  differs.
* `leanchecker -v`: 2,193/2,193 RC 0. These are all compiled modules except
  `TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified`, which `replay.sh` also leaves
  out.
* `overlay.py`: RC 0. For the patched `MaximalUnramified`, the public `.olean` and `.ir` are
  identical, `BindTau` prints "matched 52 types, changed 1 proof, added 1 private theorems", and
  `leanchecker -v` has RC 0.

## Variant with one added line

`variant-AegisBrauerSeriesV1.diff` adds `import Mathlib.NumberTheory.LSeries.Dirichlet`.

* The 21 affected modules: lean RC 0 and leanchecker RC 0 (`fixrun.log`). 20 of the 21 objects are
  byte-identical to the recorded objects; the edited module is the exception.
* Audits over this variant: all four compile with RC 0 and `paths.py` passes (axioms within
  [propext, Classical.choice, Quot.sound]; no `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat` or
  `OAI.` module). All 151 root types are identical to the recorded `CHECKED_TYPE` text. 146 of the
  151 root records are identical, including the hash of the sorted constant names
  (`audit-compare.txt`, `same-check.out`).
* The other five roots, `exact_conductor`, `coefficient`, `conductor_and_coefficients`, `eta108_psi`
  and `negative_coefficient`, each have one constant less than recorded. The overlay audit shows the
  same for three of them. All five use `AegisERH.EtaRay108.same` from `AegisEtaSevenV1`.
* Compiling the unchanged source of `AegisEtaSevenV1` with `import Mathlib` added gives
  `exact_conductor` the recorded 74,299 constants (74,298 with the shipped imports, `EtaSevenFull.*`).
  In that build `same` is the only constant that uses `Real.instStarOrderedRing` directly. For all
  eight differing records, the recorded name hash equals the hash of our names plus
  `Real.instStarOrderedRing` (`same-check.py`, `same-check.out`).

## Reading

The records of `AegisBrauerSeriesV1` and `AegisEtaSevenV1` were most likely made before the imports
were narrowed. The first needs `Mathlib.NumberTheory.LSeries.Dirichlet`, which the shipped imports do
not provide. The second matches a build with `import Mathlib`. `compile.py` keys a module on its
source, its arguments and the objects of its direct imports only (`compile.py`, lines 53-55), so
narrowing an upstream import does not invalidate a downstream record. With one added import, the
package builds and kernel-checks at its pin.

Evidence kinds: `lean_kernel` (local) for the 2,193 modules as shipped, the 21 modules of the
variant, the patched `MaximalUnramified`, and the types and axioms of the 151 roots in the variant.
Not checked: the unpatched `MaximalUnramified` under leanchecker, as in the package. Nothing is
promoted, and RH is not declared proved.
