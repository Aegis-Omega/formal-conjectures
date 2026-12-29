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

import AegisPlacesV1
import New.Reduction.ShortAndEnough
import New.Determinant.Twist.LongForms

/-!
# Price for the actual arithmetic datum

The geometric inputs are Levent Alpöge's auxiliary results in the Anthropic
readable edition, pinned by AEGIS1912/PINS.json:
`New.Reduction.ShortAndEnough` and `New.Determinant.Twist.LongForms`.
This module uses their source and target, the same translated Poincaré maps,
and the exact index of the chosen finite set of translates.
-/

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Module Submodule Real
noncomputable section

variable {P : Parameters} (D : Data P)

/-- Source forms with the normalization used by the geometric inputs. -/
def shortSource : Set D.ramifiedSourceForms :=
  {φ ∈ D.integralRamified | ∀ (g : D.chosenGL) (σ : ℂ ≃+* ℂ),
    (D.Θ 1 (D.normalizedPoincare g φ)).normSqAt σ ≤
      exp (D.mainAmount - D.m * D.totalRemainder + D.errorUnit * D.logB)}

lemma errorUnit_mul_logB :
    D.errorUnit * D.logB = D.f * D.a * D.logB ^ 4 := by
  unfold errorUnit
  ring

lemma shortSource_span : span ℂ (shortSource D) = ⊤ := by
  simpa only [shortSource, errorUnit_mul_logB] using
    D.span_short_integralRamified_eq_top

/-- The exact index and covolume estimates for one selected image family. -/
theorem actual_volume (t : Finset D.chosenGL)
    {n : ℕ} {u : Fin n → D.targetForms}
    (hu : LinearIndependent ℂ u)
    (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (himages : ∀ j, ∃ g ∈ t, ∃ φ ∈ shortSource D, D.normalizedPoincare g φ = u j) :
    (D.targetDim : ℝ) * (D.mainAmount - 3 * (D.errorUnit * D.logB)) ≤
      (n : ℝ) * (D.mainAmount - D.m * D.totalRemainder + D.errorUnit * D.logB) +
        2 * (((#t : ℝ) * finrank ℂ D.ramifiedSourceForms) * (2 * D.errorUnit)) := by
  have hcov : D.targetLattice.CovolumeLe u
      (n * (D.mainAmount - D.m * D.totalRemainder + D.errorUnit * D.logB)) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun j σ ↦ ?_
    obtain ⟨g, _, φ, hφ, heq⟩ := himages j
    rw [normSqAt_targetLattice, ← heq]
    exact hφ.2 g σ
  have hindex : D.targetLattice.IndexLe u
      ((#t : ℝ) * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
    apply D.indexLe_normalizedPoincare t
    intro j
    obtain ⟨g, hg, φ, hφ, heq⟩ := himages j
    exact ⟨g, hg, φ, hφ.1, heq⟩
  simpa only [errorUnit_mul_logB] using
    (New.Data.integral_forms_long hu hn hindex hcov)

/-- The fourth-order price for this datum at a scale with log B at least 40. -/
theorem price_of_logB (hL : 40 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB) := by
  obtain ⟨hN, t, ht, hf⟩ := D.enough_forms
  have hshare : 4 / D.b ^ 2 ≤ (1 : ℝ) / 2 := D.le_of_hasLogBound
  have hτ : 0 < (1 - 4 / D.b ^ 2) * D.targetDim := by
    have hN' : (0 : ℝ) < D.targetDim := Nat.cast_pos.mpr hN
    exact mul_pos (by linarith) hN'
  have hi : (#t : ℝ) * finrank ℂ D.ramifiedSourceForms ≤
      5 * (finrank ℂ D.targetForms : ℝ) * log (1 + 2 * exp D.logB ^ 2) := by
    simpa only [b, targetDim] using ht
  have hcost := frame_cost D.normalizedPoincare t (shortSource_span D)
    (m := D.m) (R := D.totalRemainder) (A := D.mainAmount)
    (L := D.logB) (U := D.errorUnit)
    (r := (#t : ℝ) * finrank ℂ D.ramifiedSourceForms)
    (τ := (1 - 4 / D.b ^ 2) * D.targetDim)
    hτ hf (HasLogBound.pos D).le hL (main_dominates D) hi
    (fun hu hn himages ↦ actual_volume D t hu hn himages)
  exact hcost.2.2

#print axioms actual_volume
#print axioms price_of_logB

end
end AegisOmega.Discrete.Lift

