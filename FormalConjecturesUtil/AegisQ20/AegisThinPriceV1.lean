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
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/UpperBound/Size/Estimates.lean, sum_allowedLoss_mul_log_le.
The level N is charged once, outside the harmonic sum.
At all other primes the jet estimate uses only the square root of log b.
-/

noncomputable section
namespace New.Data
open Nat ArithmeticFunction Finset Real NumberField Space NeZero Subgroup
variable {P : Parameters} (D : Data P)

def thinBudget : ℝ := 16 * D.f * D.a * (Real.sqrt D.logB) * D.logX₁ * (1 + D.logX₁) +
  240 * (D.f * D.a) * D.logB

lemma thinBudget_pos : 0 < D.thinBudget := by
  unfold thinBudget
  exact HasLogBound.pos D

lemma thinBudget_sum (U : Finset ℕ) :
    ∑ p ∈ U, D.thinAllowed p * Real.log p ≤ D.thinBudget := by
  classical
  -- Each non-level term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N` (a spare slot), `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * (Real.sqrt D.logB) * D.logX₁ * 2
  let J : Finset (ℕ × ℕ) := Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4
  -- `served (c, r)` is the `r`-th of the four numbers served by `c`.
  let served : ℕ × ℕ → ℕ := fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!
  have h_logX₁_nonneg : 0 ≤ D.logX₁ := (HasLogBound.pos D).le
  have h_logB_pos : 0 < D.logB := HasLogBound.pos D
  have hT : 0 ≤ T := by unfold T; positivity
  have h_single {p c r : ℕ} (hc_pos : 1 ≤ c) (hc_le : c ≤ ⌊D.x₁⌋₊) (hr : r < 4)
      (h_served : served (c, r) = p) : T / c ≤ ∑ u ∈ J with served u = p, T / u.1 :=
    single_le_sum (f := fun u : ℕ × ℕ ↦ T / u.1) (a := (c, r)) (fun u _ ↦ by positivity)
      (by simp [J, hc_pos, hc_le, hr, h_served])
  have h_term (p : ℕ) : D.thinAllowed p * .log p ≤
      (∑ u ∈ J with served u = p, T / u.1) +
      if p = D.N then 240 * (D.f * D.a) * D.logB else 0 := by
    rw [thinAllowed]
    by_cases hp : p ∈ D.smallNonsplitPrimes
    · rw [ite_eq_left hp]
      refine le_add_of_le_of_nonneg ?_ (by split <;> positivity)
      -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
      obtain ⟨hp_lt, hp_prime, -⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [lt_ceil] using hp
      obtain ⟨c, r, hc_pos, hc_le, hr, h_served, h_factor⟩ : ∃ c r : ℕ, 1 ≤ c ∧ c ≤ p ∧ r < 4 ∧
          served (c, r) = p ∧ (if D.IsPlusMinusOneModLifts p then D.m else 1) ≤ 2 * p / c := by
        split_ifs with hp_mod
        · obtain ⟨c, hc_pos, hc_le, h_factor, h_eq | h_eq⟩ :=
            D.exists_mul_sub_one_eq_or_mul_add_one_eq hp_prime.two_le hp_mod
          exacts [⟨c, 1, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩,
            ⟨c, 3, hc_pos, hc_le, by norm_num, h_eq, h_factor⟩]
        · exact ⟨p, 2, hp_prime.pos, le_rfl, by norm_num, rfl, by simp [hp_prime.pos]⟩
      have hp_pos : (0 : ℝ) < p := cast_pos.2 hp_prime.pos
      have h_log_p : Real.log p ≤ D.logX₁ := by grw [hp_lt, log_exp]
      calc 2 * D.thinLoss p * Real.log p
        _ ≤ 2 * (D.f * (Real.sqrt D.logB) * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [thinLoss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [T, field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    rw [ite_eq_right hp]
    split_ifs with hN
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [hN]
      linarith only [D.level_cost]
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  have hA : (∑ p ∈ U, ∑ u ∈ J with served u = p, T / u.1) ≤
      T * (4 * (1 + D.logX₁)) := by
    calc
      _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_fiberwise_eq_sum_filter, filter_subset]
      _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
        simp [J, sum_product, division_def, ← mul_sum]
      _ ≤ _ := by gcongr
  refine (sum_le_sum (s:=U) (fun p _ ↦ h_term p)).trans ?_
  rw [sum_add_distrib, thinBudget]
  refine add_le_add ?_ ?_
  · exact hA.trans_eq (by unfold T; ring)
  · rw [sum_ite_eq']
    split
    · exact le_rfl
    · positivity

theorem thinBudget_le : D.thinBudget ≤ D.squareUnit := by
  unfold thinBudget squareUnit
  have hf : (0 : ℝ) < D.f := by positivity
  have hf0 : 0 ≤ log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
  let logf (u : Bool) : D.HasLogBound u D.f (log (D.f : ℝ)) := by
    constructor
    cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
  exact D.le_of_hasLogBound (by
    clear_aux_decl
    grind (splits := 99) [D.scale_inequalities])

lemma square_small : D.x ^ 99 + 2 * D.b ≤ D.squareUnit := by
  unfold squareUnit
  exact D.le_of_hasLogBound

#print axioms thinBudget_le
#print axioms thinBudget_sum
#print axioms square_small
end New.Data
end
