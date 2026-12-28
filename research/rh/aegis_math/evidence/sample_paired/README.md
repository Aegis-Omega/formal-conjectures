# SAMPLE-02: `SampleInput` without `rank_charge` (Paired)

Source: Drive package `AEGIS-Paired-2612.zip` (Drive `19Fr17Hl8u0AYJrJWk6rGwDiDc0Ht3E3e`,
sha256 `1e0d7d9a7636a836007011a6204d9f4c6641b762544d48376354de2cb32d029b`), 26.12.2026. The two Lean
files here are byte copies of its `src/` (sha256 `0b58899a…`, `d75ef23f…`); the package's `NOTICE`,
`LICENSE` and `ATTRIBUTION.md` cover them.

Replay (2026-12-28, local, no CI): Lean 4.33.1 (`819816b2`), Mathlib `0df444a3`, against this
branch's Q20 at `8b911470` (`AegisMeshV1`, `AegisFibreIntegerV1`, `AegisWeightedCostV1` are
identical to the head).

    lean --trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false \
      -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -DmaxHeartbeats=4000000 -o M.olean M.lean
    leanchecker -v M

Both modules: lean RC 0 and leanchecker RC 0 (`*.log`). Both `.olean` files are byte-identical to
the package's `checks/*.olean` (`2602dd3d…`, `035fe0bd…`). The axioms of `factor`, `along`,
`shared`, `arithmetic_samples` and `paired_riemannHypothesis` are [propext, Classical.choice,
Quot.sound].

Constant closures (`Audit*.lean`, used constants of types and values):

* `arithmetic_samples : SampleInput`: 218,083 constants. There is no `rank_charge`, `fee_scaled`,
  `fee_places`, `signed_cost`, `cap_all`, `mul_rank_lt_two_pow` or
  `exists_entireL_quadTwist_ne_zero`, and no `FibreFee` module (`audit.log`). By module group
  (`groups.log`): Mathlib 159,460; `New` 18,800 (`Spanning` 5,419, `UpperBound` 4,059,
  `Congruences` 3,190, `Determinant` 1,982, `OneLift` 1,694, `Derivatives` 1,168, `Reduction` 839,
  `Appendix` 449); `Lib` 30,325; AEGIS 323.
* `paired_riemannHypothesis`: 218,560 constants. It adds `New.exists_entireL_quadTwist_ne_zero`
  through Q20 `rh_of_samples`, and still has no `rank_charge` (`auditRH.log`).

So the proof avoids the AEGIS wrapper `Band.rank_charge`. It still uses the determinant method of
Alpöge et al. (Anthropic edition) directly, through `New.Determinant` and `New.UpperBound`. The
package's DOKAZ.md says: "Ovo nije nezavisan AEGIS dokaz metode."

Bridge to the ZL `SampleInput` (`bridge-attempt.lean.txt`, `bridge.log`): the statement text is the
same and the definitions are copies. But the ZL module `AegisGqAnalyticV1` and the Q20 module
`FormalConjecturesUtil.AegisQ20.AegisGqAnalyticV1` declare the same constants, so one file cannot
import both: `environment already contains 'AegisOmega.GqAnalytic.quadTwist'`. The attempt is not a
module; it is kept as the record of the failure.

Evidence kinds: `lean_kernel` (local) for the two modules and the closure counts. Nothing is
promoted, and RH is not declared proved.
