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

import RHCanonicalNearPriceV1

/-!
# The canonical route condition is the Weil sign plus a nonnegative loss

From `weil_eq_pair_form`, `Re W = P + F + R − Rend − PR` exactly. The route
replaces two exact terms by proven bounds: `F ≤ (24/7)E` and `PR ≥ PE/200`.
The loss `(24/7)E − F + PR − PE/200` is ≥ 0, and the route condition
`P + (24/7)E + R ≤ Rend + PE/200` is *equivalent* to `Re W + loss ≤ 0`.
So the route is the Weil sign with margin `loss`, never weaker than it.
This does not prove RH and does not close the 13/8 window.
-/

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalRouteLossV1

open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1 AEGIS.RHCanonicalNearArchBudgetV1

variable {L : ℝ} {g : WeilCompactSmoothGV1} (d : FineLocalization L g)

/-- What the two proven bounds give away. -/
def routeLoss : ℝ :=
  ((24 / 7 : ℝ) * macroEnergy d - macroFarArchSum d) +
    (macroNearPairReserve d - (1 / 200 : ℝ) * macroNearPairEnergy d)

theorem routeLoss_nonneg : 0 ≤ routeLoss d := by
  unfold routeLoss
  linarith [canonical_macro_far_arch_sum_bound d, canonical_macro_near_pair_energy_budget d]

/-- The route condition is exactly the Weil sign with margin `routeLoss`. -/
theorem route_condition_iff
    : ((WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) ↔
      (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re + routeLoss d ≤ 0 := by
  rw [AEGIS.RHCanonicalNearPriceV1.weil_eq_pair_form d]
  unfold routeLoss
  constructor <;> intro h <;> linarith

/-- Hence the route condition can only hold when the Weil sign already holds
with room `routeLoss` to spare. -/
theorem route_condition_needs_margin
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ -routeLoss d := by
  have := (route_condition_iff d).1 h
  linarith

end AEGIS.RHCanonicalRouteLossV1

#print axioms AEGIS.RHCanonicalRouteLossV1.routeLoss_nonneg
#print axioms AEGIS.RHCanonicalRouteLossV1.route_condition_iff
#print axioms AEGIS.RHCanonicalRouteLossV1.route_condition_needs_margin
