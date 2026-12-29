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

import New.Reduction.Data.Existence

/-! Local test, not upstream. The level and its norm witness from a window shifted down by `δ`.
`exists_mul_star_eq_prime` (Existence.lean:356) needs only `N` prime and `N ≡ 1 [MOD 4]`. -/

noncomputable section
namespace New
open Finset Real NumberField

/-- Sharper lower end of `logLevelMin`, same hypotheses as `Parameters.logLevelMin_mem_Icc`. -/
lemma Parameters.logLevelMin_ge_sharp (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ} {L : ℝ}
    (hm : 2 ≤ m) (hL : 7 ≤ L) (hκ : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22))
    (h_conductor_le : (P.q₁ s * P.d : ℕ) ≤ exp L) :
    (m - 1) * (19 * L) - 15 / 2 * L ≤ P.logLevelMin s m κ M L := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm
  have hm_sub : (0 : ℝ) ≤ m - 1 := by linarith
  have h_rootDiscr : rootDiscr (P.E s) ∈ Set.Icc (1 : ℝ) (P.q₁ s * P.d : ℕ) :=
    rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne _) P.d_prime.ne_zero) P.conductor_mem_differentIdeal
  obtain ⟨h_mean_lower, -⟩ :
      (∑ τ : P.Φ s, log (κ τ : ℝ)) / Fintype.card (P.Φ s) ∈ Set.Icc 0 L :=
    sum_log_div_card_mem_Icc hκ
  obtain ⟨h_scaled_lower, -⟩ :
      log (M * rootDiscr (P.E s) / (2 * π)) ∈ Set.Icc (19 * L) (23 * L) :=
    log_mul_div_two_pi_mem_Icc hL hM (Set.Icc_subset_Icc_right h_conductor_le h_rootDiscr)
  change _ ≤ m * ((∑ τ : P.Φ s, log (κ τ : ℝ)) / Fintype.card (P.Φ s)) +
    (m - 1) * log (M * rootDiscr (P.E s) / (2 * π)) - 15 / 2 * L
  nlinarith [mul_le_mul_of_nonneg_left h_scaled_lower hm_sub,
    mul_nonneg (by linarith : (0 : ℝ) ≤ m) h_mean_lower]

/-- `exists_prime_log_mem_Icc_mul_star_eq` with the window started at `log N₋ - δ`,
`0 ≤ δ ≤ 9 L / 8`: a prime `N ≡ 1 [MOD q₂²]` with `log N₋ - δ ≤ log N ≤ log N₋ - δ + √L` and a
norm witness `y ȳ = N`. Same window hypothesis `h_window` as the original. -/
lemma Parameters.exists_prime_log_mem_Icc_mul_star_eq_of_lower (P : Parameters) {s m M : ℕ}
    {κ : P.Φ s → ℕ} {W L δ : ℝ} (hm_two : 2 ≤ m) (hL_seven : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ_mem : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM_mem : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22)) (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 9 * L / 8)
    (h_window : ∀ U ∈ Set.Icc (m * L) (24 * m * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (N : ℕ) (y : 𝓞 (P.E s)), N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
      log N ∈ Set.Icc (P.logLevelMin s m κ M L - δ) (P.logLevelMin s m κ M L - δ + √L) ∧
      y * star y = N := by
  have hm_real : (2 : ℝ) ≤ m := mod_cast hm_two
  have h_sharp := P.logLevelMin_ge_sharp hm_two hL_seven hκ_mem hM_mem h_cond
  have h_upper := (P.logLevelMin_mem_Icc hm_two hL_seven hκ_mem hM_mem h_cond).2
  have hU : P.logLevelMin s m κ M L - δ ∈ Set.Icc (m * L) (24 * m * L) :=
    ⟨by nlinarith, by linarith⟩
  obtain ⟨N, hN, h_mod, h_lower, h_upper'⟩ := h_window _ hU
  have h_four : 4 ∣ P.q₂ s ^ 2 :=
    calc 4 ∣ P.q₀ := .trans (by norm_num) P.dvd_q₀
      _ ∣ P.q₁ s * P.d := (dvd_mul_right P.q₀ (towerDeg s)).mul_right P.d
      _ ∣ P.q₂ s ^ 2 := P.q₁_mul_d_dvd_q₂.pow two_ne_zero
  obtain ⟨y, hy⟩ := P.exists_mul_star_eq_prime s hN (h_mod.of_dvd h_four)
  exact ⟨N, y, hN, h_mod, ⟨h_lower, by grw [h_upper', le_sqrt_of_sq_le hW_sq]⟩, hy⟩

end New
end

#print axioms New.Parameters.logLevelMin_ge_sharp
#print axioms New.Parameters.exists_prime_log_mem_Icc_mul_star_eq_of_lower
