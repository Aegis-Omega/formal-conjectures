# AEGIS Q20 · Fixed

This library supplies the proof used by the classical statement in
[the problem file](../../FormalConjectures/Millennium/RiemannHypothesis.lean).
The entry point is [AegisFixedRiemannV1](AegisFixedRiemannV1.lean).
It applies `AegisOmega.Discrete.Lift.rh_of_samples` from
[AegisMeshV1](AegisMeshV1.lean) to `fixed_samples`.

The analytic input is an upper bound for `x * New.primeRemainder P.d P.q₀ x`
at all sufficiently large real arguments. See [AegisFixedRealV1](AegisFixedRealV1.lean).
For each exponent strictly above one half, `fixed_power` absorbs the extra factor.
The mesh proof evaluates the bound at `r^4 + 1` and uses the upper side of
`node_interval` at `r^4`. The arithmetic construction keeps the coefficient 11 in
`IsAdmissible.mul_identitySecondMoment_le` and the original `Data.log_N_mem`.

## Source and scope

The port contains the 854 source modules reached by the Fixed imports.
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
some proof steps and version-specific API calls. The exact file hashes for this pin
are recorded in [the local verification record](../../research/rh/aegis_math/evidence/q20_port/README.md).

This route relies on Alpöge's mathematical method. The audit checks the absence of an
imported final RH theorem, the exact Mathlib statement, and the arithmetic dependencies.
Those checks establish no priority claim. The verification scope is the classical
declaration. The adjacent GRH and ERH proofs are outside it.
