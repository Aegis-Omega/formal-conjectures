# Map: what the AEGIS RH closure takes from Alpöge et al.

Built 2026-12-22 by Claude from the import closure of
`FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1` at PR head `460cbb64` (854 modules, the same
sources as the local replay recorded in HANDOFF §5). Lean 4.33.1, Mathlib `0df444a3`.

Scope: this map covers only the import closure of the one theorem
`AegisOmega.fixed_riemannHypothesis`. The 58 AEGIS modules below are the AEGIS part of that closure,
not the size of the AEGIS work. The AEGIS RH work outside it (`research/rh`, `AegisRH`,
`AEGISOverlay`: about 1,020 Lean files and 196,000 lines, with no grh-lean imports outside
`aegis_math` and `aegis_rh_weil`) is mapped in `../rh_map`.

## Split of the closure

| Part | Modules | Lines | Header |
|---|---|---|---|
| grh-lean (Alpöge et al., Anthropic readable edition) | 796 | ≈ 499,500 | `From grh-lean, based on Alpöge et al.` |
| AEGIS | 58 | ≈ 10,100 | `AEGIS arithmetic using the lower-level results of Alpöge et al.` |

From `AegisOmega.fixed_riemannHypothesis`, the traversal reaches 49,283 grh-lean declarations,
in all 796 grh-lean modules. So every grh-lean module in the closure is used.

## Interface

`interface.tsv` lists the grh-lean declarations that AEGIS declarations use directly, in their
type or body. There are 771 such declarations; after removing compiler-generated auxiliaries
(`._proof_n`, `._simp_n`, `.congr_simp`, `.eq_n`, `.eq_def`, `.match_n`) 679 remain:
325 theorems, 326 definitions, 21 inductive types and 7 constructors. 39 AEGIS modules use them.

Updated 2026-12-27 (`landau_rows/`). The nine theorem rows of the Landau end now have AEGIS
proofs. The table was regenerated with `Interface.lean`, which lists the same rows as `Map.lean`.
It went from 780 to 771 direct uses and from 688 to 679 named rows, and from 334 to 325 theorems.
The closure gained four AEGIS modules: `AegisGq{Analytic,Series,Real}V1` and
`AegisLandauRowsV1`.

| Area (grh-lean) | Named | Theorems | What it is |
|---|---|---|---|
| `New.Reduction` | 221 | 124 | data of the reduction: lattices, Poincaré sums, nonsplit primes, zeros, prime sums |
| `New.UpperBound` | 173 | 79 | objects, divisibility and size bounds |
| `Lib.Adelic` | 65 | 11 | adeles, automorphic forms, unitary representations, Hecke operators |
| `New.Spanning` | 40 | 23 | second moment, unfolding, Bessel |
| `New.OneLift` | 33 | 17 | Hecke values, lift volume and height |
| `Lib.General` | 30 | 14 | algebra and number theory |
| `New.Determinant` | 29 | 15 | twist, chain |
| `Lib.Analytic` | 20 | 19 | prime number theorem, entire L-function, prime sums |
| `New.Derivatives` | 20 | 5 | field, vacuum, divisibility |
| `New.Congruences` | 10 | 6 | first-order congruences, existence of fitting twists |
| others | 38 | 15 | `Lib.GLn`, `Lib.CM`, `Lib.Weil`, `Lib.Shimura`, `Lib.ClassField`, `Lib.PadicComparison`, `SplitDoubledV1` |

The heaviest AEGIS users are `AegisSquareArchV1` (163), `AegisThinLiftV1` (155),
`AegisSquareMapV1` (146), `AegisSquareValueV1` (146), `AegisFibreFeeV1` (143) and
`AegisGoodCoverV1` (122).

## Reading

* For this theorem, an AEGIS-independent proof needs a replacement for every row of
  `interface.tsv`, through their own closure. That closure is the whole grh-lean part, since all
  796 modules are reached. The Weil route in `../rh_map` is a separate approach and does not need
  this replacement.
* Most of the interface is not analytic. `New.Reduction`, `New.UpperBound`, `Lib.Adelic` and
  `New.OneLift` (about 500 of the 688) are the arithmetic and automorphic construction of the
  proof.
* The analytic rows (`Lib.Analytic`, and in `New.Reduction`: `entireL`, `logDerivMean`,
  `primeRemainder`, `lambdaKResidueClass`) resemble objects that the ZL line already builds on
  its own (`AegisGqAnalyticV1`: `LSeries_lamK`, `integral_primeRem`, the entire `entL`). The
  statements had not been compared when this was written. On 2026-12-27 they were compared, and
  nine rows of the Landau end were replaced (`landau_rows/`).
* This map counts dependencies. It does not judge whether any step of the proof is correct, and
  it does not declare RH proved.

## Reproduce

`Map.lean` (run with `lean`, with the closure oleans on `LEAN_PATH`) prints `IF` lines
`kind, declaration, module, AEGIS users`. `interface.tsv` is that output without the
auxiliary names listed above.
