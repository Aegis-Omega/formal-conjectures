# TWIST-01: Pólya–Vinogradov and the Gauss sum without grh-lean

Built 2026-12-27 by Claude on PR #92. This is the first cycle of replacing
`New.exists_entireL_quadTwist_ne_zero`, the last named grh-lean (Alpöge et al.) theorem at the
Landau end (`../landau_rows/README.md`). The goal is an AEGIS proof that uses no grh-lean code.

## What the Landau end needs

`AegisMeshV1.zero_exclusion` calls the lemma with `N = 18480`, `a = 9239` and `H = |im s|`.
Through `no_zero_of_cap` (`AegisObstructionV1`) it uses two facts about the prime `d` that the lemma
returns:

* (a) `entireL (quadTwist ψ d) x ≠ 0` for every real `x > β` and every `ψ` mod 18480;
* (b) `entireL (quadTwist ψ d) s ≠ 0` for every `ψ`, at the one point `s` in question.

It does not need the whole box `β ≤ re s`, `|im s| ≤ H`. Part (a) is not easier than (b). The
positivity route of ZL-12/13 excludes real zeros of twists only for `q ∈ {1, 2}`, and ZL-16 shows
that it fails for `q ≥ 3`. The zero-density argument gives (a) and (b) together.

## The cone

These are the grh-lean constants that `New.exists_entireL_quadTwist_ne_zero` reaches through types
and proofs (`Audit.lean`, `coneByModule`; modules under `FormalConjecturesUtil.AegisQ20`):

| Module | Constants | After TWIST-01 |
|---|---|---|
| `Lib.Analytic.QuadraticTwist` | 64 | 64 |
| `Lib.Analytic.DirichletTheta` | 45 | 45 |
| `Lib.Analytic.PolyaVinogradov` | 25 | 0 |
| `Lib.General.NumberTheory.ImaginaryQuadraticField` | 7 | 7 |
| `Lib.Analytic.EntireLFunction` | 5 | 5 |
| `Lib.Analytic.ZeroSymmetry` | 2 | 0 |
| Total | 148 | 121 |

The method is the classical one (Jutila 1975, Heath-Brown 1995): theta series and their Mellin
transforms, a mollifier and the three-lines theorem, a mean value over the moduli with Jacobi
symbols, and a count of the bad primes against the divergence of `∑ log p / p` over the class.

## What changed

`FormalConjecturesUtil/AegisQ20/AegisPolyaVinogradovV1.lean` (namespace `AegisOmega.Twist`, Mathlib
only) proves five statements with the types and binders of the grh-lean lemmas:

| Statement | Proof |
|---|---|
| `polya_vinogradov`: `‖∑_{0<v≤X} χ v‖ ≤ 2√q (1 + log q)` for `χ ≠ 1` | Möbius over the divisors of `q` reduces it to the primitive character mod the conductor; at most `2√(q/c)` divisors survive (`card_divisors_le`) |
| `norm_sum_le_of_isPrimitive`: `√q (1 + log q)` for primitive `χ`, `q ≠ 1` | Fourier inversion, geometric sums, Jordan's inequality and the harmonic bound |
| `norm_gaussSum_of_isPrimitive`: `‖τ(χ)‖ = √q` | Parseval on `ZMod q` and Mathlib's `gaussSum_mulShift_of_isPrimitive` |
| `exists_isPrimitive_changeLevel_eq` | Mathlib's `primitiveCharacter` |
| `prod_euler_factor_ne_zero` | `‖χ(p) p^(-s)‖` is `0` or `p^(-re s) ≠ 1` |

No call site was switched. `QuadraticTwist` is grh-lean code, and AEGIS does not edit it; the
switch comes with the AEGIS assembly (TWIST-05).

## Checks

* `lean --trust=0 -DwarningAsError=true` of the plain file against Mathlib `0df444a3`: RC=0.
* `lake --wfail build FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1` on this tree:
  EXIT 0, 8706 jobs, Lean 4.33.1, no warnings.
* `#print axioms` for each of the five: [propext, Classical.choice, Quot.sound].
* `lake env lean research/rh/aegis_math/alpoge_map/twist/Audit.lean` (output in `audit.log`):
  the five types are syntactically equal to the grh-lean types, with the same binders; the AEGIS
  proofs reach 0 grh-lean constants, the grh-lean proofs 27; the cone falls from 148 to 121.

## Next cycles

* TWIST-02: theta series of a character and their Mellin transforms, from Mathlib's Jacobi theta
  and Mellin kernels, in place of the 45 constants of `DirichletTheta`.
* TWIST-03: zero detection: a zero in the box forces a large theta tail (mollifier, three lines).
* TWIST-04: the mean square over the moduli with Jacobi symbols, with TWIST-01's Pólya–Vinogradov.
  For the character `(·/p)(·/r)` it gives `2√(pr) (1 + log pr)`, where the period bound of Drive
  `AEGIS-Pure-2712` (`PeriodsV1.off_diag`) gives `pr`.
* TWIST-05: (a) and (b) for one prime of the class, and the switch in `AegisMeshV1`.

Evidence kind: `lean_kernel` for the five statements only. Nothing is promoted, and RH is not
declared proved.
