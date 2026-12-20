import AegisSquareDataV1

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/UpperBound/Size/Estimates.lean, sum_allowedLoss_mul_log_le.
Charge the single logarithm in the jet estimate. The level N uses its
actual place estimate. The whole sum fits inside the quadratic allowance.
-/

noncomputable section
namespace New.Data
open Nat ArithmeticFunction Finset Real NumberField Space NeZero Subgroup
variable {P : Parameters} (D : Data P)

def thinBudget : ℝ := 16 * D.f * D.a * D.logB * D.logX₁ * (1 + D.logX₁)

lemma thinBudget_pos : 0 < D.thinBudget := by
  unfold thinBudget
  exact HasLogBound.pos D

lemma thinBudget_sum (U : Finset ℕ) :
    ∑ p ∈ U, D.thinAllowed p * Real.log p ≤ D.thinBudget := by
  classical
  -- Each term is at most `T / c` for some `1 ≤ c ≤ x₁`, and each `c` serves at most the four
  -- numbers `N`, `m c - 1`, `c`, `m c + 1`. So the sum is at most `4 T` times a harmonic sum.
  -- The last factor `2` of `T` comes from `m ≤ 2 p / c` for `p = m c ± 1`.
  let T : ℝ := 2 * D.f * D.a * D.logB * D.logX₁ * 2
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
  have h_term (p : ℕ) : D.thinAllowed p * .log p ≤ ∑ u ∈ J with served u = p, T / u.1 := by
    rw [thinAllowed]
    split_ifs with hp hN
    · -- A non-split prime `p < x₁`: take `c = p`, or `c` with `p = m c ± 1` if `p ≡ ±1` mod `m`.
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
        _ ≤ 2 * (D.f * D.logB * (D.a / p * (↑(2 * p) / c))) * D.logX₁ := by
          grw [thinLoss, h_factor, h_log_p, cast_div_le]
        _ = T / c := by simp [T, field]
        _ ≤ _ := h_single hc_pos (hc_le.trans (le_floor hp_lt.le)) hr h_served
    · -- The level `N` takes `c = 1`.
      calc 2 * D.m * D.f * D.b * Real.log p
        _ ≤ T / (1 : ℕ) := by
          rw [hN]
          have h₀ := mul_le_mul_of_nonneg_left D.large_scales.1
            (show 0 ≤ (D.f:ℝ) * D.a * D.logB by positivity)
          simp only [T,cast_one,div_one]
          linarith only [h₀,D.level_cost,show 0 ≤ (D.f:ℝ) * D.a * D.logB by positivity]
        _ ≤ _ := h_single (r := 0) le_rfl (le_floor (by simpa)) (by norm_num) hN.symm
    · exact (zero_mul _).trans_le (by positivity)
  have h_harmonic : ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹ ≤ 1 + D.logX₁ := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound
  calc ∑ p ∈ U, D.thinAllowed p * .log p
    _ ≤ ∑ u ∈ J, T / u.1 := by grw [sum_le_sum fun p _ ↦ h_term p,
      sum_fiberwise_eq_sum_filter, filter_subset]
    _ = T * (4 * ∑ c ∈ Icc 1 ⌊D.x₁⌋₊, (c : ℝ)⁻¹) := by
      simp [J, sum_product, division_def, ← mul_sum]
    _ ≤ T * (4 * (1 + D.logX₁)) := by gcongr
    _ = D.thinBudget := by unfold thinBudget T; ring

theorem thinBudget_le : D.thinBudget ≤ D.squareUnit := by
  have ht := D.large_scales.1
  have hp : 0 ≤ D.logX₁ := by linarith
  have h4 : 32 ≤ D.logX₁ ^ 4 :=
    le_trans (by norm_num : (32:ℝ) ≤ 1000^4) (pow_le_pow_left₀ (by norm_num) ht _)
  have h : 16 * D.logX₁ * (1 + D.logX₁) ≤ D.logB := by
    calc
      _ ≤ 32 * D.logX₁ ^ 2 := by
        nlinarith only [mul_nonneg hp (show 0 ≤ D.logX₁ - 1 by linarith)]
      _ ≤ D.logX₁ ^ 4 * D.logX₁ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = D.logX₁ ^ 6 := by ring
      _ ≤ _ := D.logX₁_pow_le_logB
  have hl : 0 < D.logB := HasLogBound.pos D
  unfold thinBudget squareUnit
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (D.f:ℝ) * D.a * D.logB by positivity)]

lemma square_small : D.x ^ 99 + 2 * D.b ≤ D.squareUnit := by
  unfold squareUnit
  exact D.le_of_hasLogBound

#print axioms thinBudget_le
#print axioms thinBudget_sum
#print axioms square_small
end New.Data
end
