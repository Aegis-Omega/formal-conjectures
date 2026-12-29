# TWIST: the quadratic-twist lemma of the Landau end without grh-lean

Built 2026-12-27 by Claude on PR #92. These cycles replace `New.exists_entireL_quadTwist_ne_zero`,
the last named grh-lean (Alpöge et al.) theorem at the Landau end (`../landau_rows/README.md`).
The goal is an AEGIS proof that uses no grh-lean code.

## What the Landau end needs

`AegisMeshV1.zero_exclusion` calls the lemma with `N = 18480`, `a = 9239` and `H = |im s|`.
Through `no_zero_of_cap` (`AegisObstructionV1`) it uses two facts about the prime `d` that the lemma
returns:

* (a) `entireL (quadTwist ψ d) x ≠ 0` for every real `x > β` and every `ψ` mod 18480;
* (b) `entireL (quadTwist ψ d) s ≠ 0` for every `ψ`, at the one point `s` in question.

It does not need the whole box `β ≤ re s`, `|im s| ≤ H`.

Correction (TWIST-02). The first version of this file said that (a) is not easier than (b) and
cited only ZL-16. That was too narrow. ZL-16 shows that the positivity route of ZL-12/13 covers only
`q ∈ {1, 2}`. The Riesz route of ZL-18..ZL-25 has no parity obstruction: it proves
`L(x, χ) ≠ 0` for real `x > 0` for every nontrivial `χ` mod 16, 32 and 64, and for 59 of the 63
mod 128 (ZL-24, ZL-25). It certifies one explicit character at a time, from finite tables over a
period. The lemma needs (a) and (b) for the same prime `d`, and `d` depends on `s` through `H`, so a
finite list of certificates does not give (a); (b) is at a non-real point. The zero-density argument
gives (a) and (b) together.

## The cone

These are the grh-lean constants that `New.exists_entireL_quadTwist_ne_zero` reaches through types
and proofs (`Audit.lean`, `coneByModule`; modules under `FormalConjecturesUtil.AegisQ20`):

| Module | Constants | After TWIST-01 | After TWIST-02 |
|---|---|---|---|
| `Lib.Analytic.QuadraticTwist` | 64 | 64 | 64 |
| `Lib.Analytic.DirichletTheta` | 45 | 45 | 0 |
| `Lib.Analytic.PolyaVinogradov` | 25 | 0 | 0 |
| `Lib.General.NumberTheory.ImaginaryQuadraticField` | 7 | 7 | 7 |
| `Lib.Analytic.EntireLFunction` | 5 | 5 | 5 |
| `Lib.Analytic.ZeroSymmetry` | 2 | 0 | 0 |
| Total | 148 | 121 | 76 |

The method is the classical one (Jutila 1975, Heath-Brown 1995): theta series and their Mellin
transforms, a mollifier and the three-lines theorem, a mean value over the moduli with Jacobi
symbols, and a count of the bad primes against the divergence of `∑ log p / p` over the class.

## TWIST-01: Pólya–Vinogradov and the Gauss sum

`FormalConjecturesUtil/AegisQ20/AegisPolyaVinogradovV1.lean` (namespace `AegisOmega.Twist`, Mathlib
only) proves five statements with the types and binders of the grh-lean lemmas:

| Statement | Proof |
|---|---|
| `polya_vinogradov`: `‖∑_{0<v≤X} χ v‖ ≤ 2√q (1 + log q)` for `χ ≠ 1` | Möbius over the divisors of `q` reduces it to the primitive character mod the conductor; at most `2√(q/c)` divisors survive (`card_divisors_le`) |
| `norm_sum_le_of_isPrimitive`: `√q (1 + log q)` for primitive `χ`, `q ≠ 1` | Fourier inversion, geometric sums, Jordan's inequality and the harmonic bound |
| `norm_gaussSum_of_isPrimitive`: `‖τ(χ)‖ = √q` | Parseval on `ZMod q` and Mathlib's `gaussSum_mulShift_of_isPrimitive` |
| `exists_isPrimitive_changeLevel_eq` | Mathlib's `primitiveCharacter` |
| `prod_euler_factor_ne_zero` | `‖χ(p) p^(-s)‖` is `0` or `p^(-re s) ≠ 1` |

## TWIST-02: theta series of a character

`FormalConjecturesUtil/AegisQ20/AegisDirichletThetaV1.lean` (namespace `AegisOmega.Twist`; Mathlib
and `AegisPolyaVinogradovV1`) gives the 21 constants of `DirichletTheta` that `QuadraticTwist` uses:
four definitions (`gaussianMonomial`, `gaussianTheta`, `thetaSeries`, `gaussianMellin`) with
definitionally equal bodies, and 17 lemmas with definitionally equal types and the same binders.

| Statement | Proof |
|---|---|
| `gaussianMellin_eq`, `exists_pos_le_norm_gaussianMellin`, `gaussianMellin_differentiableOn_and_bdd` | `gaussianMellin j s = ½ Γℝ(s + j)`: `mellin_cpow_smul` and `mellin_comp_rpow` reduce it to the Gamma integral |
| `mellin_thetaSeries`, `mellin_thetaSeries_moebius` (`Re s > 1`) | `hasSum_mellin_pi_mul_sq` and its odd form, termwise; the Möbius form from `L(χ) L(χμ) = 1` |
| `norm_gaussianTheta_char_le`: `≤ 3 q e · e^{-t}` for `χ ≠ 1` | `‖∑_{n≤N} χ(n)‖ ≤ q` and Abel summation, split at `t = 1/q` |
| `mellin_gaussianTheta_char`, `hasMellin_thetaSeries_char` (`Re s > 0`) | both sides holomorphic on `Re s > 0`, equal on `Re s > 1`; identity theorem |
| `integral_norm_thetaSeries_div` (primitive `χ`, `χ(-1) = (-1)^j`) | the functional equation `2 θ(u) = (-i)^j / (q u) · τ(χ) · conj(2 θ(1/(q u)))`, then `u ↦ 1/(q u)` on `(1/√q, ∞)` |
| bounds, measurability, Mellin holomorphy for `O(e^{-t})` | direct |

The functional equation splits the sum over `n` into classes mod `q`. Each class is a Hurwitz kernel
of Mathlib (the `evenKernel` and `oddKernel` functional equations, and the `cosKernel` and
`sinKernel` series), and the sum against `χ` is TWIST-01's `transform_eq`. With `‖τ(χ)‖ = √q` it
gives `‖thetaSeries j χ (1/(q u))‖ = ‖thetaSeries j χ u‖`.

AEGIS character work reused: the bijection `Fin q → ZMod q` of ZL-15 `sum_range_eq_univ`
(`evidence/zl01/AegisEvenObstructionV1.lean`) in `sum_range_shift_eq_zero`, and the
identity-theorem step of ZL-12a (`evidence/zl01/AegisGqContinuationV1.lean`) in
`mellin_gaussianTheta_char'`. Those are research files, so the Q20 module repeats the pattern
instead of importing them.

No call site was switched. `QuadraticTwist` is grh-lean code, and AEGIS does not edit it; the
switch comes with the AEGIS assembly (TWIST-05).

## Checks

* TWIST-01: `lean --trust=0 -DwarningAsError=true` of the plain file against Mathlib `0df444a3`:
  RC=0. `lake --wfail build FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1` on this tree:
  EXIT 0, 8706 jobs, Lean 4.33.1, no warnings.
* TWIST-02: the same for `AegisDirichletThetaV1`: RC=0, no warnings; `lake --wfail build`: EXIT 0,
  8707 jobs, no warnings.
* `#print axioms` for the five TWIST-01 statements and the 21 TWIST-02 constants:
  [propext, Classical.choice, Quot.sound].
* `lake env lean research/rh/aegis_math/alpoge_map/twist/Audit.lean` (output in `audit.log`):
  * TWIST-01: the five types are syntactically equal to the grh-lean types, with the same binders;
    the AEGIS proofs reach 0 grh-lean constants, the grh-lean proofs 27.
  * TWIST-02: the four bodies are defeq to grh-lean's (`gaussianMonomial` syntactically); the four
    definition types and two lemma types are syntactically equal, the other 15 lemma types are
    defeq (they name the definitions), all with the same binders. The AEGIS proofs reach 0 grh-lean
    constants, the grh-lean ones 47 (4 definitions, 43 theorems).
  * The cone falls from 148 to 121 with the TWIST-01 constants cut, and to 76 with the TWIST-02
    constants cut as well.

## Next cycles

Material that already exists (inventory of 2026-12-27, after TWIST-02):

* Mean value over the moduli: `selected_twist` in Drive `AEGIS-Pure-2712.patch` (six modules
  `AegisDyadic{CRT,Periods,Gram,Pool,Twist,Pure}V1`, Mathlib only): for a set `P` of odd primes
  `≤ U`, `U ≥ 100`, some prime `d ∈ (U, U⁴]` has `(Σ_{p∈P} (p/d))² ≤ 128 |P| log U`. Compiled here
  against Mathlib `0df444a3` with `lean --trust=0`: RC=0 for all six after two renames in core
  (`ite_eq_left` → `if_pos`, `ite_eq_right` → `if_neg`, six places in two files); axioms
  [propext, Classical.choice, Quot.sound].
* Zero counting for one fixed `d`, with a Möbius mollifier and Jensen/Blaschke factors: Drive
  `AEGIS-Density-2712.zip` (`AegisDisk*` modules, Lean 4.34.1; not compiled here) and §4 of the
  Drive paper "Potpisana energija na svakoj potencijskoj mreži". Three lines: Drive
  `AEGIS-Mean-2712.zip`.
* Real axis: ZL-18..ZL-25 (mod 16, 32, 64, 128); Bagua Bias, Octet and Crest (mod 64, Mathlib
  only); the Drive certificate "Realna osa modulo 18480" (all 3839 nonprincipal characters,
  `|L(σ, χ)| > 0.0001806` on `[1/2, 1]`; BigInt computation, no Lean replay). None of them covers
  the twists `ψχ_d`.

Not found anywhere (all 114 branches, Drive): an AEGIS proof of `exists_entireL_quadTwist_ne_zero`.
The Drive packages Density, Width, Finer, Bands, Resonance and Mean call it to choose `d`. The
missing link is zero detection for `ψχ_d` uniformly in `d`: a zero in the box must force a large
Legendre sum, which `selected_twist` then excludes for the chosen `d`.

* TWIST-03: that detection step, reusing the `AegisDisk*` zero counting.
* TWIST-04: port `AEGIS-Pure-2712` into Q20 (the two renames above) and extend it from `(p/d)` over
  primes to the coefficients that the detection step produces.
* TWIST-05: (a) and (b) for one prime of the class, and the switch in `AegisMeshV1`.

Evidence kind: `lean_kernel` for the five TWIST-01 statements and the 21 TWIST-02 constants only.
Nothing is promoted, and RH is not declared proved.
