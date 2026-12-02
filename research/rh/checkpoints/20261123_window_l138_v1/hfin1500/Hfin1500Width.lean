import Hfin1500CorrectionBounds
import CvSPrimeFiveV1

open Finset

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0

def modeAt (L : ℝ) (n : ℤ) : ℝ := -(2 * Real.pi * n / L) ^ 2 - 1 / 4

/-- Explicit relative drift of the actual frequency multiplier. -/
theorem mode_width_drift {L : ℝ} (hL : |L - 13 / 8| ≤ 1 / 10 ^ 18) (n : ℤ) :
    |modeAt L n - mode n| ≤ (4 / 10 ^ 18) * |mode n| := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hL
  have hL₁ : 1 ≤ L := by linarith
  have hL₂ : L + 13 / 8 ≤ 4 := by linarith
  have hLpos : 0 < L := by linarith
  have hR : |((13 / 8 : ℝ) / L)^2 - 1| ≤ 4 / 10 ^ 18 := by
    have e : ((13 / 8 : ℝ) / L)^2 - 1 =
        ((13 / 8 - L) * (13 / 8 + L)) / L^2 := by
      field_simp
      ring
    rw [e, abs_div, abs_mul, abs_sub_comm (13 / 8), abs_of_pos (by linarith : 0 < (13 / 8 : ℝ) + L),
      abs_of_pos (sq_pos_of_pos hLpos), div_le_iff₀ (sq_pos_of_pos hLpos)]
    calc
      _ ≤ (1 / 10 ^ 18) * 4 :=
        mul_le_mul hL (by linarith) (by linarith) (by norm_num)
      _ ≤ _ := by
        have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL₁ 2
        linarith
  let S : ℝ := (2 * Real.pi * n / (13 / 8)) ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have e : modeAt L n - mode n = -S * ((((13 / 8 : ℝ) / L)^2) - 1) := by
    unfold modeAt mode S
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_nonneg hS, abs_of_neg (mode_neg n)]
  calc
    _ ≤ S * (4 / 10 ^ 18) := mul_le_mul_of_nonneg_left hR hS
    _ ≤ _ := by change S * (4 / 10 ^ 18) ≤ _ * -(-S - 1 / 4); linarith

def g0At (L : ℝ) (n : ℤ) : ℝ := 1 / modeAt L n

def g1At (L : ℝ) (n : ℤ) : ℝ := n * g0At L n

/-- The same archived t0 remains a valid gamma approximation across the interval. -/
theorem reciprocal_width_error {L : ℝ} (hL : |L - 13 / 8| ≤ 1 / 10 ^ 18)
    {n : ℤ} (hn : n ∈ freq) : |g0At L n - t0 n| ≤ (1 / 10 ^ 15) * |t0 n| := by
  have hAt : modeAt L n < 0 := by unfold modeAt; linarith [sq_nonneg (2 * Real.pi * (n : ℝ) / L)]
  have hbase := mode_neg n
  have h := mode_width_drift hL n
  have hAt' : (1 - 4 / 10 ^ 18) * |mode n| ≤ |modeAt L n| := by
    have hh := abs_sub_abs_le_abs_sub (mode n) (modeAt L n)
    rw [abs_sub_comm] at hh
    linarith
  have hInv : |g0At L n - g0 n| ≤ (8 / 10 ^ 18) * |g0 n| := by
    have e : g0At L n - g0 n = (mode n - modeAt L n) / (modeAt L n * mode n) := by
      unfold g0At g0
      field_simp [hAt.ne, hbase.ne]
    rw [e, abs_div, abs_mul, abs_sub_comm,
      div_le_iff₀ (mul_pos (abs_pos.mpr hAt.ne) (abs_pos.mpr hbase.ne)), g0, abs_div, abs_one]
    rw [show (8 / 10 ^ 18 : ℝ) * (1 / |mode n|) * (|modeAt L n| * |mode n|) =
      (8 / 10 ^ 18) * |modeAt L n| by field_simp [hbase.ne]]
    calc
      _ ≤ (4 / 10 ^ 18) * |mode n| := h
      _ ≤ (8 / 10 ^ 18) * ((1 - 4 / 10 ^ 18) * |mode n|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hAt' (by positivity)
  have hr := reciprocal_error_zero_strong hn
  have hh := abs_sub_abs_le_abs_sub (g0 n) (t0 n)
  calc
    _ ≤ |g0At L n - g0 n| + |g0 n - t0 n| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g0At L n - g0 n) (g0 n - t0 n)
    _ ≤ _ := by linarith [abs_nonneg (t0 n)]

/-- Both mixed normalization lower bounds survive with the same gamma and
rounded vectors. This controls the denominators in the two corrections. -/
theorem correction_denominators_width {L : ℝ} (hL : |L - 13 / 8| ≤ 1 / 10 ^ 18) :
    (1 - 1 / 10 ^ 15) * A0 ≤ ∑ n ∈ freq, t0 n * g0At L n ∧
    (1 - 1 / 10 ^ 15) * A1 ≤ ∑ n ∈ freq, t1 n * g1At L n := by
  refine ⟨mixed_norm_lower _ _ (fun _ => reciprocal_width_error hL), mixed_norm_lower _ _ ?_⟩
  intro n hn
  rw [g1At, t1, ← mul_sub, abs_mul, abs_mul, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (reciprocal_width_error hL hn) (abs_nonneg _)

/-- The explicit interval stays between the same two integer log thresholds. -/
theorem width_log_thresholds {L : ℝ} (hL : |L - 13 / 8| ≤ 1 / 10 ^ 18) :
    Real.log 5 < L ∧ L < Real.log 6 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hL
  have h5 := AEGIS.CvSPrimeFiveV1.log5_bounds.2
  have h2 := AEGIS.CvSTauPrimeL12V1.log2_bounds.1
  have h3 := AEGIS.CvSTauPrimeL12V1.log3_bounds.1
  norm_num [AEGIS.CvSPrimeFiveV1.l5Hi, AEGIS.CvSTauPrimeL12V1.l2Lo,
    AEGIS.CvSTauPrimeL12V1.l3Lo] at h5 h2 h3
  have e : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]
  constructor <;> linarith

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.mode_width_drift
#print axioms AEGIS.Hfin1500Binding.reciprocal_width_error
#print axioms AEGIS.Hfin1500Binding.correction_denominators_width
#print axioms AEGIS.Hfin1500Binding.width_log_thresholds
