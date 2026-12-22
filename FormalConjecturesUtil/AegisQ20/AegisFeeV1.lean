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

public import FormalConjecturesUtil.AegisQ20.AegisColengthV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The index budget grows at most linearly in the long logarithm

The price of the level is charged once. At all smaller non-split primes
we may now pay the plain harmonic sum and no exceptional residue factor.
-/

noncomputable section
namespace New.Data
open Nat ArithmeticFunction Finset Real
variable {P : Parameters} (D : Data P)

lemma indexFee_nonneg (p : ℕ) : 0 ≤ D.indexFee p := by
  have hb : 0 < D.b := HasLogBound.pos D
  unfold indexFee
  split_ifs <;> positivity

lemma large_scales : 1000 ≤ D.logX₁ ∧ 1000 ≤ D.logB := by
  have ht : 1000 ≤ D.logX₁ := by
    linarith only [D.logX_le_logX₁, D.mul_log_logB_le_logX, D.constantBound_le,
      (le_constantBound (P:=P)).1]
  exact ⟨ht, by linarith only [ht,D.logX₁_le_logB]⟩

lemma level_cost : D.m * D.f * D.b * Real.log D.N ≤ 120 * (D.f * D.a) * D.logB := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hl : 0 < D.logB := HasLogBound.pos D
  calc
    _ ≤ D.m * D.f * D.b * (30 * D.m * D.logB) :=
      mul_le_mul_of_nonneg_left D.log_N_mem_Icc.2 (by positivity)
    _ = 30 * (D.m:ℝ)^2 * (D.f * D.b * D.logB) := by ring
    _ ≤ 30 * (4 * D.x) * (D.f * D.b * D.logB) := by
      gcongr
      exact D.m_sq_mem_Icc.2
    _ = _ := by rw [D.cast_a]; ring

lemma short_log_fee : 15 * D.logX₁ * (1 + D.logX₁) ≤ D.logB := by
  have ht := D.large_scales.1
  have ht' : 0 ≤ D.logX₁ := by linarith
  have h4 : 30 ≤ D.logX₁ ^ 4 :=
    le_trans (by norm_num : (30:ℝ) ≤ 1000^4) (pow_le_pow_left₀ (by norm_num) ht _)
  calc
    _ ≤ 30 * D.logX₁ ^ 2 := by
      nlinarith only [ht,mul_nonneg ht' (show 0 ≤ D.logX₁ - 1 by linarith)]
    _ ≤ D.logX₁ ^ 4 * D.logX₁ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    _ = D.logX₁ ^ 6 := by ring
    _ ≤ _ := D.logX₁_pow_le_logB

def indexBudget : ℝ := 121 * (D.f * D.a) * D.logB

lemma indexBudget_nonneg : 0 ≤ D.indexBudget := by
  have hl : 0 < D.logB := HasLogBound.pos D
  unfold indexBudget
  positivity

lemma indexFee_sum (U : Finset ℕ) :
    ∑ p ∈ U, D.indexFee p * Real.log p ≤ D.indexBudget := by
  classical
  let I := Icc 1 ⌊D.x₁⌋₊
  let C : ℝ := 15 * D.f * D.a * D.logX₁
  let A : ℝ := D.m * D.f * D.b * Real.log D.N
  have ht : 0 < D.logX₁ := HasLogBound.pos D
  have hC : 0 ≤ C := by unfold C; positivity
  have hN : 0 < Real.log D.N := HasLogBound.pos D
  have hb : 0 < D.b := HasLogBound.pos D
  have hA : 0 ≤ A := by unfold A; positivity
  have hpt (p : ℕ) : D.indexFee p * Real.log p ≤
      (if p ∈ I then C * (p:ℝ)⁻¹ else 0) + if p = D.N then A else 0 := by
    have ha : 0 ≤ if p = D.N then A else 0 := by split <;> first | assumption | exact le_rfl
    have hc : 0 ≤ if p ∈ I then C * (p:ℝ)⁻¹ else 0 := by split <;> positivity
    rw [indexFee]
    by_cases hp : p ∈ D.smallNonsplitPrimes
    · obtain ⟨hpx,hprime,-⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [Nat.lt_ceil] using hp
      have hi : p ∈ I := mem_Icc.mpr ⟨hprime.pos,Nat.le_floor hpx.le⟩
      have hp_pos : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
      have hlog : Real.log p ≤ D.logX₁ := by grw [hpx, log_exp]
      rw [ite_eq_left hp, ite_eq_left hi]
      apply le_add_of_le_of_nonneg _ ha
      calc
        _ ≤ 15 * D.f * D.a / (p:ℝ) * D.logX₁ := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = _ := by unfold C; rw [div_eq_mul_inv]; ring
    rw [ite_eq_right hp]
    apply le_add_of_nonneg_of_le hc
    by_cases he : p = D.N
    · subst p; simp [A]
    · simp [he]
  have hhr : ∑ p ∈ I, (p : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [I,harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc
    _ ≤ ∑ p ∈ U, ((if p ∈ I then C * (p:ℝ)⁻¹ else 0) + if p = D.N then A else 0) :=
      sum_le_sum fun p _ => hpt p
    _ = ∑ p ∈ U.filter (· ∈ I), C * (p:ℝ)⁻¹ + (if D.N ∈ U then A else 0) := by
      rw [sum_add_distrib, ← sum_filter, sum_ite_eq']
    _ ≤ (∑ p ∈ I, C * (p:ℝ)⁻¹) + A := by
      apply _root_.add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (fun p h => (mem_filter.mp h).2)
          (fun p _ _ => by positivity)
      · split <;> first | exact le_rfl | exact hA
    _ ≤ C * (1 + D.logX₁) + A := by
      rw [← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hhr hC) le_rfl
    _ = D.f * D.a * (15 * D.logX₁ * (1 + D.logX₁)) + A := by unfold C; ring
    _ ≤ D.f * D.a * D.logB + 120 * (D.f * D.a) * D.logB :=
      add_le_add (mul_le_mul_of_nonneg_left D.short_log_fee (by positivity)) D.level_cost
    _ = _ := by unfold indexBudget; ring

#print axioms level_cost
#print axioms indexFee_sum
end New.Data
end
