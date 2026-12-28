# SAMPLE-01: how strong `SampleInput` is

`AegisSampleStrengthV1.lean` proves `grh_of_samples`. Under `SampleInput`, no Dirichlet L-function
modulo 18480 vanishes in `re s > 1/2`: `entL ψ s ≠ 0` for all 3840 characters ψ.

Build environment: Lean 4.33.1, Mathlib `0df444a3`, and the 31 modules of the `joint_selection` closure
from `AEGIS-Mean-Bagua-4331-2712` (HANDOFF §5 MEAN-BAGUA-01). Their list and hashes are in `modules.tsv` of
the Drive evidence `AEGIS-MEAN-BAGUA-01-kernel-replay-2026-12-28.zip`. No grh-lean module is imported.

`strength.log` records the checks:

- `lean --trust=0 -j1 --tstack=400000 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`: RC 0.
- `leanchecker -v AegisSampleStrengthV1`: RC 0.
- Axioms: [propext, Classical.choice, Quot.sound].

Consequence: a proof of `SampleInput` without `rank_charge` would be a proof of GRH for every character
modulo 18480, RH included, without the determinant method of Alpöge et al.
