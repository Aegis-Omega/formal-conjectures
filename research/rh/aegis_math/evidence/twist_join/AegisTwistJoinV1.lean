/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import AegisTwistSelectV1
import AegisPure9239V1

/-!
# AEGIS Ω: the two AEGIS twist selections in one environment

`AegisOmega.DiscreteZL.Lift.twistSelection` (Q19: TWIST-03..05, on the TWIST-01/02 modules of
PR #92) and `AegisOmega.KernelMean.Packet.Dyadic.joint_selection` (Drive package
`AEGIS-Mean-Bagua-4331-2712`, built on `AEGIS-TwistBox-Q18-2712`) are two proofs of the same
proposition `TwistSelection` of `AegisMeshZLV1` (Q18). This module imports both. Proofs of one
proposition are definitionally equal, so `twistSelection_eq_joint` is `rfl`; it type-checks only
because both constants have the type `TwistSelection`. Either proof closes the Landau end, which
then needs only `SampleInput`.
-/

namespace AegisOmega.DiscreteZL.Lift

/-- The Q19 selection and the Mean–Bagua selection are the same proof of `TwistSelection`. -/
theorem twistSelection_eq_joint :
    twistSelection = AegisOmega.KernelMean.Packet.Dyadic.joint_selection := rfl

/-- The Landau end with the Mean–Bagua selection; `rh_of_sampleInput` uses the Q19 one. -/
theorem rh_of_sampleInput_joint (h : SampleInput) : _root_.RiemannHypothesis :=
  rh_of_samples AegisOmega.KernelMean.Packet.Dyadic.joint_selection h

end AegisOmega.DiscreteZL.Lift
