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

import New.Spanning.Unfolding.FillingAdmissible

/-! Local test, not upstream. `log_N_mem_Icc` (LevelAndTwists.lean:234) and the `HasLogBound`
instance for `log N` (L242) from the lowered window `logLevelTarget - δ ≤ log N`, `δ ≤ 9 logB / 8`.
The stock bound `m log b ≤ log N₋` has no room for `δ`; the sharper `(m-1) 19 log b - 15/2 log b`
from the same ingredients as `logLevelMin_mem_Icc` does. -/

noncomputable section
namespace New.Data
open NumberField Set Nat WeilData Parameters Real
variable {P : Parameters} (D : Data P)

/-- Sharper lower end: `(m - 1) 19 log b - 15/2 log b ≤ log N₋`. -/
lemma logLevelTarget_ge_sharp :
    (D.m - 1) * (19 * D.logB) - 15 / 2 * D.logB ≤ D.logLevelTarget := by
  have h_one_le_weight (τ : D.Φ) : (1 : ℝ) ≤ D.weight τ := D.le_of_hasLogBound
  have h_two_le_m : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  have hm_real : (2 : ℝ) ≤ D.m := mod_cast h_two_le_m
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hM : (D.M : ℝ) ∈ Icc (exp D.logB ^ 20) (exp D.logB ^ 22) := D.M_mem_Icc
  have h_conductor_le : (P.q₁ D.towerExp * P.d : ℕ) ≤ exp D.logB := D.le_of_hasLogBound
  have h_rootDiscr : rootDiscr (P.E D.towerExp) ∈ Icc (1 : ℝ) (P.q₁ D.towerExp * P.d : ℕ) :=
    rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero) P.conductor_mem_differentIdeal
  obtain ⟨h_mean_lower, -⟩ :
      (∑ τ : P.Φ D.towerExp, log (D.weight τ : ℝ)) / Fintype.card (P.Φ D.towerExp) ∈
        Icc 0 D.logB :=
    sum_log_div_card_mem_Icc fun τ ↦ ⟨h_one_le_weight τ, D.weight_le_b τ⟩
  obtain ⟨h_scaled_lower, -⟩ :
      log (D.M * rootDiscr (P.E D.towerExp) / (2 * π)) ∈ Icc (19 * D.logB) (23 * D.logB) :=
    log_mul_div_two_pi_mem_Icc hL hM (Icc_subset_Icc_right h_conductor_le h_rootDiscr)
  rw [logLevelTarget_eq_logLevelMin]
  change _ ≤ D.m * ((∑ τ : P.Φ D.towerExp, log (D.weight τ : ℝ)) / Fintype.card (P.Φ D.towerExp)) +
    (D.m - 1) * log (D.M * rootDiscr (P.E D.towerExp) / (2 * π)) - 15 / 2 * D.logB
  have hm_sub : (0 : ℝ) ≤ D.m - 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h_scaled_lower hm_sub,
    mul_nonneg (by linarith : (0 : ℝ) ≤ D.m) h_mean_lower]

/-- Same conclusion as `log_N_mem_Icc`, from the lowered window. -/
lemma log_N_mem_Icc_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB) :
    Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := D.le_of_hasLogBound
  have hL : (7 : ℝ) ≤ D.logB := D.le_of_hasLogBound
  have hm : (10000 : ℝ) ≤ D.m := mod_cast D.ten_thousand_le_m
  have h_sharp := D.logLevelTarget_ge_sharp
  obtain ⟨-, h_min_le⟩ := D.logLevelTarget_mem_Icc
  constructor <;> nlinarith

/-- Same instance as LevelAndTwists.lean:242, from the lowered window. -/
lemma hasLogBound_log_N_of_lower {δ : ℝ} (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ Real.log D.N) (hhi : Real.log D.N ≤ D.logLevelTarget + √D.logB)
    {u : Bool} :
    D.HasLogBound u (Real.log D.N) (D.logX / 2 + Real.log D.logB + (if u then 32 else 0)) :=
  .of_mem_Icc (D.m * D.logB) (30 * D.m * D.logB) (D.log_N_mem_Icc_of_lower hδ' hlo hhi)
    (by cases u <;> grind [D.scale_inequalities])

end New.Data
end

#print axioms New.Data.logLevelTarget_ge_sharp
#print axioms New.Data.log_N_mem_Icc_of_lower
#print axioms New.Data.hasLogBound_log_N_of_lower
