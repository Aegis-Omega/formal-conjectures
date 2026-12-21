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

namespace New.Data
open Finset Real Filling Subgroup MulAction Fintype Shape NeZero NumberField
variable {P : Parameters} (D : Data P)

theorem mainSecondMoment_ratio_of_lower {δ : ℝ} (hδ : 0 ≤ δ)
    (hlo : D.logLevelTarget - δ ≤ log D.N) (hhi : log D.N ≤ D.logLevelTarget + √D.logB) :
    -(D.f * D.k * D.logB / 4) - 2 * (D.f * D.k * δ) ≤
        log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)) ∧
      log (D.filling.mainSecondMoment / D.filling.identitySecondMoment) -
        (D.f * D.k * (log D.M - 15 / 2 * D.logB) +
          log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)) ≤
      D.f * D.k * D.logB / 4 := by
  -- Insert the sizes of the degree, of the ratio of the masses and of `N` into the formula for the
  -- ratio. All factorials cancel except `(k - 1)!`.
  have k_le_r : D.k ≤ D.r := D.k_le_r
  have k_pos : 0 < D.k := D.k_pos
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  have M_pos : 0 < D.M := pos D.M
  have deg_pos : 0 < D.filling.besselDegree := D.filling.besselDegree_pos
  have rd_pos : 0 < rootDiscr D.E := rootDiscr_pos D.E
  have dim_pos : 0 < Fintype.card D.filling.BesselCoord := card_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have h_order : (D.filling.unipotentOrder : ℝ) =
      D.M ^ (D.f * (D.ϱ * (2 * D.k + 2 * D.ϱ + 1))) := by
    rw [unipotentOrder, Shape.k, card_X₀, Nat.cast_pow]
    rfl
  -- The range of `N`, and `N ^ k - 1` against `N ^ k`.
  have log_N : (D.f * D.k) • log D.N ∈
      Set.Icc ((D.f * D.k) • (D.logLevelTarget - δ)) ((D.f * D.k) • (D.logLevelTarget + √D.logB)) :=
    (nsmul_right_mono _).mapsTo_Icc ⟨hlo, hhi⟩
  have log_pred_le : D.f • log (D.N ^ D.k - 1) ≤ D.f • log (D.N ^ D.k) :=
    nsmul_le_nsmul_right (log_le_log pred_pos (sub_one_lt _).le) _
  have log_ratio : D.f • log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f • (2 / D.N : ℝ) :=
    nsmul_le_nsmul_right D.log_pow_div_pow_sub_one_le _
  have mul_mean_log_weight_eq :
      D.k * D.m * (D.f * ((∑ v : D.Φ, log (D.weight v)) / D.f)) =
      D.k * D.m * ∑ v : D.Φ, log (D.weight v) := by rw [mul_div_cancel₀ _ (ne _)]
  -- The degree and the ratio of the masses, with their factorials.
  have log_deg : log D.filling.besselDegree + D.f * ∑ l ∈ Ico (D.k - 1) D.r, log l.factorial ∈
      Set.Icc (∑ v : D.Φ, D.m * ((D.k - 1) * log (D.weight v)))
        (∑ v : D.Φ, D.m * (D.r * (log (D.weight v) + D.x⁻¹))) :=
    D.log_filling_besselDegree_mem_Icc
  have mass_ratio : |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
        log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := D.abs_sum_log_mass_ratio_sub_le
  have first_factorial : D.f * ∑ i ∈ Ico (D.k - 1) D.k, log i.factorial =
      D.f * ∑ i ∈ {D.k - 1}, log i.factorial := by rw [D.k.Ico_pred_singleton k_pos]
  -- The remaining terms are small against `f k log b`.
  have rest_small :
      |D.f * (D.m - 1) * (D.ϱ * log (D.M * D.rootDisc / 2 / π) + log (√D.rootDisc / 2 / π)) -
      D.m * ∑ v : D.Φ, log (D.weight v)| ≤ D.f * D.k * D.logB / 4 - (log (1 + D.b⁻¹ ^ 9) +
        D.m * (D.m * ∑ v : D.Φ, log (D.weight v) + D.f * D.r * D.x⁻¹) + D.f * D.k * √D.logB) :=
    le_sub_iff_add_le.mpr D.le_of_hasLogBound
  rw [mainSecondMoment_div_identitySecondMoment_eq, h_order]
  simp only [eq_tsub_of_add_eq D.r_add_one] at *
  -- Expand the logarithms and the sums: `sum_range_sub` telescopes the mass terms, and
  -- `sum_range_id` evaluates the sums of the indices. What is left is linear in the logarithms, in
  -- the sums of `log i!` and in `log b`.
  simp (disch := intros; first | positivity | omega) only [log_div, log_mul, log_pow, log_sqrt,
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_range_id, ← Nat.choose_two_right,
    card_univ, logLevelTarget, abs_le, ↓sum_Ico_eq_sub, Set.mem_Icc, sum_sub_distrib, ← mul_sum,
    sum_singleton, ← sum_mul, ← Nat.cast_sum _ (·), ↓sum_range_sub (log <| mass D.E ·)] at *
  push_cast (disch := apply D.nat_le_of_hasLogBound) [Nat.cast_choose_two, ← add_assoc,
    m_eq_two_mul_varrho_add_two] at *
  have hfk : (0:ℝ) ≤ D.f * D.k * δ := by positivity
  constructor <;> linarith

/-- Threshold 9 from the lowered window; same proof as `mainSecondMoment_ratio_ge_nine_of_lower`
(evidence/q19/second_moment_nine), here with `h_lower` supplied by `mainSecondMoment_ratio_of_lower`. -/
theorem mainSecondMoment_ratio_ge_nine_of_window {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ log D.N) (hhi : log D.N ≤ D.logLevelTarget + √D.logB) :
    D.b ^ (9 * (D.k * D.f)) ≤ D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
  have M_pos : (0 : ℝ) < D.M := Nat.cast_pos.2 (pos D.M)
  have ratio_pos : 0 < D.filling.mainSecondMoment / D.filling.identitySecondMoment := by
    have order_pos : 0 < D.filling.unipotentOrder := by simp [← card_reducedImage_besselU]
    rw [mainSecondMoment_div_identitySecondMoment_eq]
    positivity [D.filling.besselDegree_pos, mass_pos D.E D.k, mass_pos D.E D.r, D.pow_sub_one_pos]
  have log_factor_nonneg :
      0 ≤ log (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f) :=
    mod_cast log_natCast_nonneg (Fintype.card D.filling.BesselCoord * (D.k - 1).factorial ^ D.f)
  have level_ge : (D.f * D.k : ℝ) * (19 * D.logB) ≤ D.f * D.k * log D.M := by
    gcongr
    simpa using log_le_log (by positivity) (D.le_of_hasLogBound : D.b ^ 19 ≤ D.M)
  have hfk : (0 : ℝ) ≤ D.f * D.k := by positivity
  have hδfk : D.f * D.k * δ ≤ D.f * D.k * (9 * D.logB / 8) := mul_le_mul_of_nonneg_left hδ' hfk
  obtain ⟨h_lower, -⟩ := D.mainSecondMoment_ratio_of_lower hδ hlo hhi
  rw [← log_le_log_iff (by positivity) ratio_pos, log_pow, log_exp]
  push_cast
  linarith

/-- Field form: `b^(9kf) 𝒟_id ≤ 𝒟_main`, the hypothesis `h9` of evidence/q19/nine with
`S = D.filling`, from the lowered window. Same step as FillingAdmissible.lean:768–771. -/
theorem pow_nine_mul_identitySecondMoment_le_of_window {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 9 * D.logB / 8)
    (hlo : D.logLevelTarget - δ ≤ log D.N) (hhi : log D.N ≤ D.logLevelTarget + √D.logB) :
    D.filling.b ^ (9 * (D.shape.k * Core.numInfPlaces D.E)) * D.filling.identitySecondMoment ≤
      D.filling.mainSecondMoment := by
  have h_energy : 0 < D.filling.identitySecondMoment :=
    mul_pos (Nat.cast_pos.2 Nat.card_pos)
      (Nat.cast_pos.2 D.filling_fits.finrank_levelSpace_eq_sourceDim.2.2)
  have h_rank : D.shape.k = D.k := D.card_X₀
  rw [h_rank]
  exact (le_div_iff₀ h_energy).1 (D.mainSecondMoment_ratio_ge_nine_of_window hδ hδ' hlo hhi)

/-- `δ = 0`: the stock window gives the threshold-9 field form. -/
example : D.filling.b ^ (9 * (D.shape.k * Core.numInfPlaces D.E)) *
    D.filling.identitySecondMoment ≤ D.filling.mainSecondMoment :=
  D.pow_nine_mul_identitySecondMoment_le_of_window le_rfl
    (by have h : (0 : ℝ) < D.logB := HasLogBound.pos D; linarith)
    (by simpa using D.log_N_mem_Icc_logLevelTarget.1) D.log_N_mem_Icc_logLevelTarget.2

end New.Data
#print axioms New.Data.mainSecondMoment_ratio_of_lower
#print axioms New.Data.mainSecondMoment_ratio_ge_nine_of_window
#print axioms New.Data.pow_nine_mul_identitySecondMoment_le_of_window
