import AegisSplitAssemblyV1
import AegisSplitPrimeV1
import AegisSplitPlacesV1
import AegisScaleV1

/-!
# A quantitative obstruction to using one dimension

The number compared here is log W, not the size of a remainder, running
time, or threshold. The obstruction concerns the exact IsLargeScale
premises. It is not a lower bound for all possible constructions.
-/
namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section

private lemma ell_bounds {y : ℝ} (hy : 100 ≤ y) :
    ell y ≤ 9 / 8 * log (5184 * y) ∧ ell y ≤ y / 4 := by
  have hp : 0 < y := by linarith
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have hk := Real.log_le_sub_one_of_pos (show 0 < y / 16 by positivity)
  constructor
  · have h₁ : (4:ℝ)^8 ≤ 5184*y := by linarith
    have h := log_le_log (by norm_num) h₁
    rw [log_pow] at h
    push_cast at h
    rw [ell, show (20736:ℝ)*y = 4*(5184*y) by ring,
      log_mul (by norm_num) (by positivity)]
    linarith only [h]
  · have h₁ : 20736 * y ≤ 2^19 * (y/16) := by linarith
    have h := log_le_log (by positivity) h₁
    rw [log_mul (by positivity : (2:ℝ)^19 ≠ 0) (by positivity : y/16 ≠ 0),log_pow] at h
    push_cast at h
    unfold ell
    linarith

theorem splitBudget_upper {y : ℝ} (hy : 100 ≤ y) :
    splitBudget y ≤ 2 * √(y * log (5184*y)) := by
  obtain ⟨h₁,h₂⟩ := ell_bounds hy
  have hp : 0 < y := by linarith
  have h₀ : 0 ≤ ell y := log_nonneg (by linarith)
  have hl : 0 ≤ log (5184*y) := log_nonneg (by linarith)
  have hs : side y ≤ 21/4 * √(y * log (5184*y)) := by
    unfold side
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    refine ⟨by positivity,?_⟩
    have h := mul_le_mul (show 22*y+44 ≤ 23*y by linarith) h₁ h₀ (by positivity)
    linarith only [h, mul_nonneg hp.le hl]
  have he : ell y ≤ 3/4 * √(y * log (5184*y)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have h := mul_le_mul h₂ h₁ h₀ (by positivity)
    linarith only [h, mul_nonneg hp.le hl]
  unfold splitBudget
  linarith only [he,hs]

private theorem factor_floor (P : Parameters) : (130000:ℝ)^2 < factor P := by
  have hq : 18480 ≤ P.q₀ := Nat.le_of_dvd (NeZero.pos _) P.dvd_q₀
  have hd : 9239 ≤ P.d := by
    have h : 18480 ≤ 2*(P.d+1) := Nat.le_of_dvd (by omega)
      (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
    omega
  have hq' : 18480 ≤ (P.q₀:ℝ) := by exact_mod_cast hq
  have hd' : 9239 ≤ (P.d:ℝ) := by exact_mod_cast hd
  unfold factor
  exact lt_of_lt_of_le (by norm_num : (130000:ℝ)^2 < 99*18480*9239) (by gcongr)

/-- Every window satisfying the older interface has log width more
than 65000 times the split log width, at the same y. -/
theorem common_dimension_gap {P : Parameters} {j : ℕ} {y W : ℝ}
    (h : P.IsLargeScale j y W) : 65000 * splitBudget y < log W := by
  have hy := h.hundred_le
  have hp : 0 < y := by linarith
  have hl : 0 < log (5184*y) := Real.log_pos (by linarith)
  have hs : 130000 * √(y * log (5184*y)) < √(factor P * y * log (5184*y)) := by
    apply (Real.lt_sqrt (by positivity)).mpr
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (factor_floor P) hp) hl
  have hv := budget_near_minimum h
  unfold budget at hv
  linarith only [splitBudget_upper hy,hs,hv]

/-- The two requirements are jointly met on the new scale while no
common dimension qualifies at that very scale. -/
theorem split_not_common (P : Parameters) :
    ∀ᶠ y : ℝ in atTop,
      (∃ j, P.PrimeScale j y (exp (splitBudget y))) ∧
       P.SparseScale y (exp (splitBudget y)) ∧
       ¬ ∃ k, P.IsLargeScale k y (exp (splitBudget y)) := by
  filter_upwards [split_prime_scale P, eventually_ge_atTop (100:ℝ),
    splitBudget_top.eventually_ge_atTop 0] with y h hy hp
  obtain ⟨j,_,hj⟩ := h
  refine ⟨⟨j,hj⟩,split_places hj hy,?_⟩
  rintro ⟨k,hk⟩
  have hv := common_dimension_gap hk
  rw [log_exp] at hv
  linarith

#print axioms splitBudget_upper
#print axioms common_dimension_gap
#print axioms split_not_common
end
end AegisOmega.Discrete.Lift
