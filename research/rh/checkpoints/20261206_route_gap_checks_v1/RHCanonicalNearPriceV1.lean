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

import RHCanonicalNearArchBudgetV1
import RHCanonicalBlockBudgetV1

/-!
# What the canonical route needs from the prime term after the near bound

`P` = signed prime quadratic, `F` = far Archimedean sum, `E` = macro energy,
`R` = macro diagonal reserve, `Rend` = the two endpoint diagonal reserves,
`PR` = near pair reserve, `PE` = near pair energy.

The path identity `N + PR + Rend = 2R` is exact, so the near Archimedean sum
uses up twice the diagonal reserve. Once it is substituted, `R` appears with a
*plus* sign. This file does not prove RH and does not close the 13/8 window.
-/

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalNearPriceV1

open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1 AEGIS.RHCanonicalNearArchBudgetV1

variable {L : ℝ} {g : WeilCompactSmoothGV1} (d : FineLocalization L g)

/-- Exact: `Re W = P + F + R − Rend − PR`. No estimate is used. -/
theorem weil_eq_pair_form :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + macroFarArchSum d +
        macroDiagonalReserve d - macroEndpointReserve d - macroNearPairReserve d := by
  linarith [canonical_macro_near_far_arithmetic_identity d,
    canonical_macro_near_pair_reserve_identity d]

/-- With every proven bound applied (far `F ≤ (24/7)E`, pair `PR ≥ PE/200`):
`Re W ≤ P + (24/7)E + R − Rend − PE/200`. -/
theorem weil_upper_after_near :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d - macroEndpointReserve d -
        (1 / 200 : ℝ) * macroNearPairEnergy d := by
  linarith [weil_eq_pair_form d, canonical_macro_far_arch_sum_bound d,
    canonical_macro_near_pair_energy_budget d]

/-- The route closes if `P + (24/7)E + R ≤ Rend + PE/200`. -/
theorem route_closes_if
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 := by
  linarith [weil_upper_after_near d]

/-- That sufficient condition forces the prime term below
`Rend + PE/200 − (247/70)E`, because the proven reserve is `R ≥ E/10`. -/
theorem route_condition_prime_price
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) :
    (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re ≤
      macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d -
        (247 / 70 : ℝ) * macroEnergy d := by
  linarith [AEGIS.RHCanonicalBlockBudgetV1.canonical_macro_diagonal_budget d]

end AEGIS.RHCanonicalNearPriceV1

#print axioms AEGIS.RHCanonicalNearPriceV1.weil_eq_pair_form
#print axioms AEGIS.RHCanonicalNearPriceV1.weil_upper_after_near
#print axioms AEGIS.RHCanonicalNearPriceV1.route_closes_if
#print axioms AEGIS.RHCanonicalNearPriceV1.route_condition_prime_price
