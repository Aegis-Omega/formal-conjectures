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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisSquareDataV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Families of twists with a seven-sixths logarithmic denominator bound

Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC.
Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Congruences/FitTwistsExist.lean (clearing sum and family).

We keep the local twists and the five original estimates. We compare their
sum directly with `f a (log b)^(7/6) / (m k)` and use that smaller bound for
every lift in the chosen family.
-/

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- The total clearing cost and the class number term fit the square budget. -/
lemma New.Selmer.sum_clearingBound_add_padicValNat_le_square {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.squareBudget := by
  calc _ = ∑ l ∈ T, (localDefectBound D l : ℝ) * log l +
        (1 + 2 * D.t) * ∑ l ∈ T, (twistError l D : ℝ) * log l +
        ∑ l ∈ T, (denominatorError D l).toReal * log l +
        ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
        ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [clearingBound, ENNReal.coe_toNNReal_eq_toReal]
        ring
    _ ≤ 4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + D.x ^ 4000 + log D.chosenGroupOrder + D.x ^ 30 := by
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT,
          (isNegligible_denominatorError D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.squareBudget := by
      have hf : (0 : ℝ) < D.f := by positivity
      have hf0 : 0 ≤ Real.log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
      let logf (u : Bool) : D.HasLogBound u D.f (Real.log (D.f : ℝ)) := by
        constructor
        cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
      exact D.le_of_hasLogBound (by
        clear_aux_decl
        clear * - D hf0
        grind (splits := 99) [D.scale_inequalities])

/-- One choice of twists works simultaneously for every lift index. -/
lemma New.exists_square_family {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.SquareFamily θ := by
  have h_twist (κ : PrimePadicIso) : ∃ τ : D.MFoldTwist, Nat.Coprime κ.1 τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.2 (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError κ.1 D * log (κ.1 : ℕ))) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.2 (τ.powTwist j) j
        (clearingBound D κ.1 * log (κ.1 : ℕ) +
          padicValNat κ.1 (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log (κ.1 : ℕ)) :=
    have : ThePrime κ.1 := ⟨⟩
    exists_mFoldTwist_hasDenominatorsLe D ⟨κ.2⟩
  choose θ h_coprime h_ratio h_denominators using h_twist
  -- it remains to sum the bounds over the primes
  have h_error (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) : ∑ l ∈ T, twistError l D * log l ≤ D.x₁ :=
    ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound
  exact ⟨θ,
    { coprime := h_coprime
      height_le j p s hp := HeightLe.of_le h_error fun κ ↦ h_ratio κ j p s hp
      exists_denominator_bound j := ⟨_, sum_clearingBound_add_padicValNat_le_square D, fun κ ↦
        h_denominators κ j⟩ }⟩

#print axioms New.Selmer.sum_clearingBound_add_padicValNat_le_square
#print axioms New.exists_square_family
