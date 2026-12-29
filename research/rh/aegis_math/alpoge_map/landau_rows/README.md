# Landau end: the grh-lean lemmas replaced

Built 2026-12-27 by Claude on PR #92. It continues `../interface.tsv`, which lists the grh-lean
declarations (Alpöge et al.) that AEGIS uses directly. Regenerated with `../Interface.lean` after
this change, the table lost exactly the nine rows below: 688 → 679 named rows, 334 → 325
theorems. No row was added.

## What changed

`FormalConjecturesUtil/AegisQ20/AegisLandauRowsV1.lean` proves nine statements that the Landau
end `AegisOmega.Discrete.Lift.rh_of_samples` took from grh-lean. Each one has the name, binders
and type of the grh-lean lemma, and no grh-lean lemma is used in its proof:

| Row (`New.*`) | AEGIS proof |
|---|---|
| `LSeries_lambdaKResidueClass_eq_add_logDerivMean` | ZL-08a `LSeries_lamK`, by `rfl` between the definitions |
| `analyticAt_logDerivMean_of_one_le_re` | ZL-07 `analyticAt_Gq` |
| `ofReal_re_logDerivMean_one` | ZL-10 `Gq_one_im` |
| `analyticAt_entireL` | ZL `entL_diff` |
| `analyticOrderNatAt_entireL_eq_zero_iff` | Mathlib: identity theorem, `entireL χ 1 ≠ 0` |
| `tendsto_sub_mul_logDerivMean` | Mathlib, plus a new lemma: `(z - ρ) f'/f → ord_ρ f` at a zero of finite order. Mathlib has it only for simple zeros |
| `lambdaKResidueClass_nonneg`, `lambdaKResidueClass_le_two_mul_vonMangoldt` | Mathlib: values of the Legendre symbol |
| `sum_vonMangoldt_div_le` | Mathlib: `Λ * ζ = log` and `N/n ≤ 2⌊N/n⌋` |

The definitions `entireL`, `quadTwist`, `chiK`, `logDerivMean` and `lambdaKResidueClass` are, by
`rfl`, the ZL definitions `entL`, `quadTwist`, `chiK`, `Gq` and `lamK`. The ZL modules
`AegisGq{Analytic,Series,Real}V1` are now in the Q20 tree as module ports. Only their header and
imports differ from `../../evidence/zl01`; Series also turns off one unused-variable linter.

Call sites only change their namespace: 16 in `AegisObstructionV1` and 1 each in `AegisMeshV1`,
`AegisChordV1`, `AegisFixedTailV1` and `AegisFixedRegionV1`. `AegisFixedRegionV1` also gets one
new import.

## Checks

* Build: `lake --wfail build FormalConjecturesUtil.AegisQ20.AegisLandauRowsV1
  FormalConjecturesUtil.AegisQ20.AegisMeshV1 FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1`,
  EXIT 0, 9563 jobs, Lean 4.33.1, Mathlib `0df444a3`. It rebuilt all 30 modules that import a
  changed module. `rh_of_samples` and `fixed_riemannHypothesis` depend on the axioms
  [propext, Classical.choice, Quot.sound].
* `Audit.lean`, `comparePairs`: all nine types are definitionally equal to the grh-lean types,
  with the same binders. Eight are also syntactically equal. `tendsto_sub_mul_logDerivMean`
  differs only in an instance argument.
* `Audit.lean`, `report`: the nine AEGIS proofs reach grh-lean only through 5 definitions and the
  5 auxiliary proofs inside them (`chiK._proof_1`, `logDerivMean._proof_{1,2}`,
  `quadTwist._proof_{1,2}`). The nine grh-lean lemmas reach 54 grh-lean constants, 47 of them
  theorems.
* `Audit.lean`, `frontier` and `directUses`. Before (`audit_before.log`) was measured on the local
  plain build of grh-lean 72fead10 with the unchanged bodies. After (`audit_after.log`) was
  measured on the module build of this tree.
  * `frontier` lists the grh-lean constants the AEGIS part of `rh_of_samples` touches.
    * Before: 18. Ten of them are named theorems: the nine rows and
      `New.exists_entireL_quadTwist_ne_zero`.
    * After: 10. The only named grh-lean theorem left is `New.exists_entireL_quadTwist_ne_zero`.
    * The other nine are vocabulary: 5 definitions, the equation lemma `entireL.eq_1`,
      `logDerivMean._proof_{1,2}` and the instance `instFactPrimeValNat` (`⟨d.prop⟩`).
  * `directUses` lists the grh-lean constants used directly by `AegisDiscreteV1`,
    `AegisObstructionV1` and `AegisMeshV1`: 20 before, 11 after.

## Side effect

The Landau end now imports the ZL modules, and `AegisGqAnalyticV1` imports all of Mathlib.
One module that depends on it changed its direct uses: `AegisFibreFeeRealV1` no longer uses the
grh-lean instances `New.QuadField.instNeZeroNat` and
`New.QuadField.instFactEqNatHModOfNatOfPrimeSevenModEight`; instance search now finds the
instances elsewhere. Other modules still use both, so their rows stay.

## Not covered

* `New.exists_entireL_quadTwist_ne_zero` (`Lib/Analytic/QuadraticTwist.lean`): zero density for
  quadratic twists. It is the one deep grh-lean theorem left in the Landau end, and AEGIS has no
  counterpart. The elementary mean-value part is in Drive `AEGIS-Pure-2712.patch`
  (`selected_twist`), without the zero detection.
* `SampleInput` and its producer. `rank_charge` dominates 88 % of the grh-lean declarations
  (HANDOFF Q13 on #104). Nothing here touches it.
* The closure of `fixed_riemannHypothesis` still imports all 796 grh-lean modules.

Evidence kind: `lean_kernel` for the nine statements and the measurements above. RH is not
proved here, and no evidence kind is promoted.
