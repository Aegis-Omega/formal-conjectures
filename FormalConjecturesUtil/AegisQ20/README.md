# AEGIS Q20 · classical RH declarations

The Fixed, Radix and Mark modules each construct a term of Mathlib's
`_root_.RiemannHypothesis`. They use the method of Alpöge et al.
The problem declaration in [the statement file](../../FormalConjectures/Millennium/RiemannHypothesis.lean)
is a separate target. This change leaves its proof body untouched.

* [Fixed](AegisFixedRiemannV1.lean) applies `AegisOmega.Discrete.Lift.rh_of_samples` from
  [AegisMeshV1](AegisMeshV1.lean) to `fixed_samples`.
* [Radix](AegisRadixRootV1.lean) chooses the alphabet using the dimension of the box.
* [Mark](AegisMarkRootV1.lean) reuses [the rounding lemma](AegisRadixPackV1.lean).
  It counts marked places in conjugate pairs and sums the two parts of the
  prime weight separately. The local index bound is in
  [AegisMarkLocalV1](AegisMarkLocalV1.lean). The change of scale of the
  operator, the determinant estimate and the rank comparison are in
  [Operator](AegisMarkOperatorV1.lean), [Height](AegisMarkHeightV1.lean) and
  [Rank](AegisMarkRankV1.lean). The real bound `AegisOmega.Band.signed` is
  one-sided. With `y = log x > 0`, `AegisOmega.Band.price_ratio` gives the
  exact ratio `1 / y` of the new rate to `AegisOmega.Tower.profile y`.
  This comparison concerns the two upper-bound profiles. The constants
  in the two bounds can differ.
  The final term is `AegisOmega.Band.mark_riemannHypothesis`.

The analytic input is an upper bound for `x * New.primeRemainder P.d P.q₀ x`
at all sufficiently large real arguments. See [AegisFixedRealV1](AegisFixedRealV1.lean).
For each exponent strictly above one half, `fixed_power` absorbs the extra factor.
The mesh proof evaluates the bound at `r^4 + 1` and uses the upper side of
`node_interval` at `r^4`. The arithmetic construction keeps the coefficient 11 in
`IsAdmissible.mul_identitySecondMoment_le` and the original `Data.log_N_mem`.

## Source and scope

The original Fixed port comprised 854 source modules.
Of these, 494 are under `Lib` and 302 under `New`. They adapt the readable edition
of Levent Alpöge's work by Anthropic, PBC, from
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src).
The other 58 files assemble the AEGIS route, including adaptations of that work.
The Split baseline in this fork was `8db0e4268ab2edd998ae19913cd6e8ed160664e6`.
See [NOTICE](NOTICE), [LICENSE](LICENSE) and [ATTRIBUTION.md](ATTRIBUTION.md).
The attribution list is the upstream list for the full edition. Some files in that list
are outside this import set.

The source was moved into the Lean module system on 4.33.1.
That explains the provenance note in each header. The active toolchain is always the
pin in the checkout. The port changes module paths, visibility, resource options,
some proof steps and version-specific API calls. The [original verification record](../../research/rh/aegis_math/evidence/q20_port/README.md)
documents the historical Fixed port. Its pins apply only to the sources it lists.

This route relies on Alpöge's mathematical method. The audit checks the absence of an
imported final RH theorem, the exact Mathlib statement, and the arithmetic dependencies.
Those checks establish no priority claim. The verification scope is the classical
declaration. The adjacent GRH and ERH proofs are outside it.
