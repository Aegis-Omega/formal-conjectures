# JOIN-REVIEW-01: what AEGIS derives, what it imports, what only joins, and what is new

Static review of the source code. No Lean run here. Operator request (forwarded review):
separate original AEGIS derivations, imported lemmas, proof joins and new independent
arithmetic, and do not claim or deny priority before comparing statements and proofs.

## Inputs

| Package | Drive id | SHA-256 | Checked here |
|---|---|---|---|
| `AEGIS-Eta108-Join-437-2812.zip` (3,999,670 B) | `1MjbBSfEXa67G-uvqIXn8UtcDbKjU06ns` | `a543a80eee527bc39b0dbc2d9b749fcf18e191ffa494192319e1916ea799b0a1` | `sha256sum -c SHA256SUMS` OK, 110/110; `DOKAZ.md` equals Drive `1lzqkszM...` |
| `AEGIS-Bagua-Eta108-Artin-437-2812.zip`, base of the 2,265 reused modules | `1St1thBI9oUC3q4EDiIHeVkobhuFrgpMV` | `a10cbe0ef9be88f28821c1a8a6ba752e60d73aed72477b28c5102f81ca4b7ccd` | ETA108-01..03 |
| `AEGIS-Moving-2812.zip` | `1thtj72lA4rh_wM6RtNajX3m6IYKQtQnw` | `f5ebd4a96a4c826e196309acc5d2dd0b09096e67960feb7821863bd5c5e7a791` | MOVING-RECEIPTS-01 |
| `AEGIS-Inert-9239-2812.zip` | `1i4msbKb_K3HVRkVwdFdne-KlgwFRdf6d` | `7b0872a1dabb83f05aaad80169f140d155d222e9814baca4029700f95779aa73` | MOVING-RECEIPTS-01 |

The Join sources are `src.tar.xz` (1,208 files: the 1,092 `join` modules and the vendored OAI tree).
`closure_list.py` and `oai_edges.py` compute import closures from `import` lines only.
A declaration can only use constants of modules in its import closure.
So a module missing from the closure cannot be used. A module present in it is not
necessarily used: for that the constant graph is needed, which needs a kernel replay.

## The four roles

| Role | What it is, with the source location |
|---|---|
| Imported results | OpenAI's openai/math at `0a7d702b`, vendored under `OAI/` (about 1,010 files). It enters at 12 AEGIS modules, which import 15 OAI modules directly (`oai-interface.txt`; the same 12 at Lean 4.34.1 in Moving). In `AegisQuietPrimeV1` (`finite_cap`), the Inert DOKAZ names OpenAI's `chebotarev`, `hasDigitPrimes`, `arithmeticBound` (`Activation/Theorem.lean`) and `gainLowerBound` (`Comparison/UnboundedGain.lean`). The Inert RH proof imports 7 of the 12 interface modules, including `AegisQuietPrimeV1`. TauCeti `1fb0789b` gives class field theory and Hecke L-functions to the Eta108 consumers. Mathlib throughout. |
| Original AEGIS derivations | Inert-9239 (`AegisInertRiemannV1`, with `finite_cap` in `AegisQuietPrimeV1`): one prime `d ≡ 9239 mod 18480`, the inert residue, the forced Frobenius class and the excess bands, giving `inert_zero_exclusion` and `Inert.inert_riemannHypothesis`. Moving: `family_vanish` (`AegisMovingCapV1`) and `relative_order` (`AegisMovingRelativeV1`), giving `ord_s ζ_k = [k:ℚ] ord_s ζ` in `1/2 < Re s < 1`, then `degree_free` and `continued_erh` (`AegisMovingERHV1`). `AegisMovingRelativeV1` and `AegisMovingERHV1` are themselves interface modules: they import OAI `Zeta.Continuation` and `Primes.FrobHecke`. Eta108 lane in the base package (TauCeti based): `EtaRay108.exact_erh`, `pair_hecke`, `BrauerSum.actual`, `match_erh`, `product_and_order`, `residual_formula` and `residual_strict`. The dyadic sieve that ends in `quadratic_many`. |
| Proof joins | Short terms that combine the above. `Moving.simultaneous := ⟨continued_erh, lines, Primitive.generalized_riemann_hypothesis⟩` and `Moving.joint := ⟨Inert.inert_riemannHypothesis, simultaneous⟩`. In `AegisMovingEta108V1.lean`, 12 theorems: `eta108_p3`, `eta108_hecke`, `tauceti_all`, `cubic_to_splitting`, `binary`, `every_sum`, `all_fields_paid`, `eta108_order`, `pair_paid`, `zero_index`, `packet_nonzero`, `integral_factor_nonzero`. |
| New independent arithmetic | `AegisOmega.KernelMean.Packet.Dyadic.quadratic_many` (`AegisSieveLevelsV1.lean`, lines 79–122). |

## Statements read in the source

`eta108_p3` (lines 22–24):

    theorem eta108_p3 :
        ∀ s : ℂ, 0 < s.re → s.re < 1 → mellin EtaFricke108.φ s = 0 → s.re = 1/2 :=
      (EtaRay108.exact_erh.mp (extended_riemann_hypothesis S3.K)).2

This is Moving's `extended_riemann_hypothesis` for `S3.K`, pushed through the second
component of `exact_erh : ERH K ↔ ERH F ∧ P3`. There is no condition on `Im s`.

`eta108_hecke : HeckeGRH S3.ψ ∧ HeckeGRH (S3.ψ^2)` uses `pair_hecke`
(`heckeLFunctionC ψ = Lη` and `heckeLFunctionC (ψ^2) = Lη`), `strip_zero` and
TauCeti's divisor convention. It closes both Hecke factors from `eta108_p3`.

`all_fields_paid (k)` has the form `∃ a, satisfies k a ∧ ∀ s, OffLine s → gain a s = 0 ∧ residual a s = 0 ∧ residual a s < degree k`.
The record `a` is chosen before `s`. `satisfies k a` states the Euler product identity
`(ζ_k/ζ)^deg = ∏ series^a` for `Re s > 1`, and `deg·(mult k s − mult ℚ s) = gain a s` for all `s`.
The vanishing comes from `extended_riemann_hypothesis k` and `ℚ` through `OffLine.order_zero`.
So these are consequences of ERH, not inputs to it.

`quadratic_many (he : 0 < ε)`: there are `C, L > 0` such that for all `Q`, `β > 1/2` and `H`, for all
large `U`, and for every finite family `(ι, I, P, a)` with `packetSupport P U`, there is a nonempty
set `S` of naturals with `U² ≤ |S| · (L log U)`. Every `d ∈ S` satisfies `multiLevel Q ε β H U d`,
that is, `d` is prime, `U < d ≤ U^(2+ε)`, `d % 18480 = 9239`, and `twistFree d q s` for every `1 ≤ q ≤ Q`
and every `s` with `β ≤ Re s` and `|Im s| ≤ H`. Each such `d` also satisfies `rows I P a d ≤ C · packetMass I P a`.
`twistFree d q s` says `entL (quadTwist ψ d) s ≠ 0` for every Dirichlet character `ψ` mod `q`.
`packetMass` groups the coefficients by the odd square class before squaring.
The quantifier order is as the package states: `C, L` before `Q, β, H`, and `S` after the family.

## Checks and results

1. Closure of `quadratic_many` (`quadratic_many-closure.txt`): 51 modules, 49 AEGIS modules and
   2 Q20 modules (`AegisDirichletThetaV1`, `AegisPolyaVinogradovV1`), plus Mathlib.
   It contains no OAI module, no TauCeti module, no Moving, Inert or Eta108 module.
   Its statement has no hypothesis about zeros. None of the 51 sources contains `axiom`, `sorry`,
   `admit`, `native_decide`, `implemented_by` or `extern`.
   Attribution in these sources: `AegisTwistStripV1` credits the choice of a twist and the Mellin
   transform of a truncated Möbius theta series to Alpöge et al. (grh-lean, `Analytic/QuadraticTwist`).
   The two Q20 modules restate grh-lean statement shapes with proofs written in AEGIS and say no
   grh-lean code is used. The package's graph gives 74,831 declarations and 0 OAI declarations
   (`external_claim` until replayed).
2. OpenAI's terminal theorems are not shipped (`oai-terminal-theorems.tsv`).
   `OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean` (`riemannHypothesis`) and
   `FormalConjectures.lean` (`GRH.generalized_riemann_hypothesis`, `ERH.extended_riemann_hypothesis`)
   are absent from the Join, Moving and Inert vendor trees. No vendored OAI file names them.
   So they cannot be in any closure.
3. No feedback into Moving: the closures of `AegisMovingJointV1` and `AegisInertRiemannV1`
   contain none of `AegisMovingEta108V1`, `AegisEtaFactorsV1` and `AegisSieveLevelsV1`.
4. Stale reuse (`stale-reuse.tsv`): the Join keeps the original Eta108 objects of
   `AegisBrauerSeriesV1` (`03523dd3...`, from a source that does not compile as shipped, ETA108-02)
   and `AegisEtaSevenV1` (`cdef2b74...`) in its `reuse` lane. The closure of `AegisMovingEta108V1`,
   so of `eta108_p3`, contains both. The closure of `quadratic_many` contains neither.
   A replay of the Join from source needs the fix1 base (ETA108-03). The package's kernel check of
   the exported closure checks those objects. It does not show that the shipped sources reproduce them.

## Priority

Not assessed. No statement-by-statement or proof-by-proof comparison has been made with OpenAI's
ERH manuscript and formalization (openai/math history line 28, family 384, December 11, 2026),
with Alpöge et al., or with other literature. This review neither claims nor denies priority.

## Corrections to earlier statements in chat

* "No RH, GRH or ERH proof independent of Alpöge exists": wrong, and said without a Drive search.
  Inert-9239 and Moving were on Drive, and their stored closure data has no grh-lean `New.` or `Lib.` constant.
* "Moving is an assembly with an OpenAI core" and "the core is OpenAI's": incomplete. The split
  above is the precise statement. It shows where the OpenAI lemmas enter and that `quadratic_many`
  does not use them. It does not decide originality or priority.

## Evidence kinds

Statements, terms and import closures: static source review (not a kernel kind).
Kernel results recorded by the Join package (`--trust=0` 1,092/1,092, `leanchecker` 31/31,
`--fresh PrimeRoot` RC 0 after the §7.16 transport): `external_claim` here.
Kernel replay of the Join on this host: `open`. Moving at Lean 4.34.1: MOVING-02.
Nothing is promoted. RH is not declared proved.
