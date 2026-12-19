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

import AEGISOverlay.RHActualUniversalFineGramV1

open scoped BigOperators
open AEGIS.WeilDisjointEnergyV2 AEGIS.RHGramExpansionV13 AEGIS.WeilMixedAlgebraV2
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHFineGoalIsWeilSignV1

/-- The remaining goal `actualMixedDefect ≤ (5671/3200)·∑E` is, for any atoms whose
Gram sum is the Weil form of `g`, exactly the Weil inequality with the diagonal slack. -/
theorem remaining_goal_iff (g : WeilCompactSmoothGV1) (n : ℕ)
    (gs : Fin (n + 1) → WeilCompactSmoothGV1)
    (hgram : (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (∑ i, ∑ j, B (gs i) (gs j)).re) :
    AEGIS.RHActualMixedDefectV1.actualMixedDefect n gs ≤
        (5671 / 3200 : ℝ) * ∑ i, energy (gs i).1 ↔
      (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤
        ∑ i, ((B (gs i) (gs i)).re + (5671 / 3200 : ℝ) * energy (gs i).1) := by
  unfold AEGIS.RHActualMixedDefectV1.actualMixedDefect
  rw [hgram, Finset.sum_add_distrib, ← Finset.mul_sum]
  constructor <;> intro h <;> linarith

/-- With the diagonal margins, the remaining goal implies the Weil sign `Re W(g⋆g) ≤ 0`
for `g` itself: it is at least as strong as the RH sign for that packet. -/
theorem remaining_goal_implies_weil_sign (g : WeilCompactSmoothGV1) (n : ℕ)
    (gs : Fin (n + 1) → WeilCompactSmoothGV1)
    (hdiag : ∀ i, (5671 / 3200 : ℝ) * energy (gs i).1 ≤ -(B (gs i) (gs i)).re)
    (hgram : (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (∑ i, ∑ j, B (gs i) (gs j)).re)
    (hgoal : AEGIS.RHActualMixedDefectV1.actualMixedDefect n gs ≤
        (5671 / 3200 : ℝ) * ∑ i, energy (gs i).1) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 := by
  have h := (remaining_goal_iff g n gs hgram).1 hgoal
  have hle : ∑ i, ((B (gs i) (gs i)).re + (5671 / 3200 : ℝ) * energy (gs i).1) ≤ 0 :=
    Finset.sum_nonpos fun i _ => by linarith [hdiag i]
  linarith

end AEGIS.RHFineGoalIsWeilSignV1

#print axioms AEGIS.RHFineGoalIsWeilSignV1.remaining_goal_iff
#print axioms AEGIS.RHFineGoalIsWeilSignV1.remaining_goal_implies_weil_sign
