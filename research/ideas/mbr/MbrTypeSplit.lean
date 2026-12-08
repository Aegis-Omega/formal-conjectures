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

import Mathlib

/-!
# MBR checkpoint (2): Type I + Type II against the full detector

For any split `full = I' + II'` of a detector on the window `[X, 2X)`, the window energies
satisfy `E(full) ≤ 2 E(I') + 2 E(II')` and `E(II') ≤ 2 E(full) + 2 E(I')`. So once
`E(I') = o(X²)` (§8.12), a bound `E(full) = O(B)` with `X² = O(B)` holds exactly when
`E(II') = O(B)` does. This is the formal form of the circularity noted in REZULTATI §8.13(3):
after §8.12 the remaining obligation is the full detector bound itself.
-/

namespace VortexIdeas.MbrPeriodic

open Finset Filter Asymptotics

/-- Energy of a sequence on the window `[X, 2X)`. -/
noncomputable def windowEnergy (X : ℕ) (f : ℕ → ℝ) : ℝ := ∑ n ∈ Ico X (2 * X), f n ^ 2

theorem windowEnergy_nonneg (X : ℕ) (f : ℕ → ℝ) : 0 ≤ windowEnergy X f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem windowEnergy_add_le (X : ℕ) (a b : ℕ → ℝ) :
    windowEnergy X (fun n ↦ a n + b n) ≤ 2 * windowEnergy X a + 2 * windowEnergy X b := by
  unfold windowEnergy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg (a n - b n)]

/-- **Transfer through a negligible part.** If `E(I') = o(X²)` and `X² = O(B)`, then
`E(I' + II') = O(B) ↔ E(II') = O(B)`. -/
theorem windowEnergy_isBigO_iff (I II : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hI : (fun X : ℕ ↦ windowEnergy X (I X)) =o[atTop] (fun X : ℕ ↦ (X : ℝ) ^ 2))
    (hB : (fun X : ℕ ↦ (X : ℝ) ^ 2) =O[atTop] B) :
    (fun X : ℕ ↦ windowEnergy X (fun n ↦ I X n + II X n)) =O[atTop] B ↔
      (fun X : ℕ ↦ windowEnergy X (II X)) =O[atTop] B := by
  have hIB : (fun X : ℕ ↦ windowEnergy X (I X)) =O[atTop] B := hI.isBigO.trans hB
  have key : ∀ (f g : ℕ → ℝ), (∀ X, 0 ≤ f X) → (∀ X, 0 ≤ g X) →
      (∀ X, f X ≤ 2 * windowEnergy X (I X) + 2 * g X) → g =O[atTop] B → f =O[atTop] B := by
    intro f g hf hg hle hgB
    have hsum : (fun X ↦ 2 * windowEnergy X (I X) + 2 * g X) =O[atTop] B :=
      (hIB.const_mul_left 2).add (hgB.const_mul_left 2)
    refine IsBigO.trans ?_ hsum
    refine IsBigO.of_bound 1 (Eventually.of_forall fun X ↦ ?_)
    rw [one_mul, Real.norm_of_nonneg (hf X),
      Real.norm_of_nonneg (by linarith [windowEnergy_nonneg X (I X), hg X])]
    exact hle X
  constructor
  · intro h
    refine key _ _ (fun X ↦ windowEnergy_nonneg _ _) (fun X ↦ windowEnergy_nonneg _ _)
      (fun X ↦ ?_) h
    have := windowEnergy_add_le X (fun n ↦ I X n + II X n) (fun n ↦ -I X n)
    have hneg : windowEnergy X (fun n ↦ -I X n) = windowEnergy X (I X) := by
      unfold windowEnergy; simp
    simp only [add_neg_cancel_comm] at this
    linarith
  · intro h
    exact key _ _ (fun X ↦ windowEnergy_nonneg _ _) (fun X ↦ windowEnergy_nonneg _ _)
      (fun X ↦ windowEnergy_add_le X (I X) (II X)) h

#print axioms windowEnergy_add_le
#print axioms windowEnergy_isBigO_iff

end VortexIdeas.MbrPeriodic
