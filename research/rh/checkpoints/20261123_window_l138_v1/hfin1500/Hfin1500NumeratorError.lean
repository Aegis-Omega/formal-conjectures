import Hfin1500GapAllowances

open Finset AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSMomentBasisV1
open AEGIS.CvSCrossCertV1 AEGIS.CvSRowTailV1 AEGIS.CvSRelRowHarmV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

private def coeff (c : Fin 719 → ℂ) : ℤ → ℂ :=
  lowCoeff (13 / 8) (fun i => sinSqSupport (center i)) (fun i => sinSqWeight (center i)) c

private def actualE := cvsEntry 5 (13 / 8)
private def dyadicE (E : ℤ → ℤ → ℤ) (n m : ℤ) : ℝ := (E n m : ℝ) / 2 ^ 128

private def pairedRow (M : ℤ → ℤ → ℝ) (g : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑ m ∈ freq, M n m * g m

private theorem true_numerator (c : Fin 719 → ℂ) (g : ℤ → ℝ) :
    dot (yRow c) (fun n => (g n : ℂ)) =
      ∑ n ∈ freq, coeff c n * ((2 * Real.pi * pairedRow actualE g n : ℝ) : ℂ) := by
  unfold dot yRow
  change (∑ n ∈ freq, crossRow 5 (13 / 8)
    (lowFreq fun i => sinSqSupport (center i)) (coeff c) n * (g n : ℂ)) = _
  rw [lowFreq_eq_freq]
  simp_rw [crossRow_eq, rowEntry_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp only [pairedRow, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  unfold actualE
  rw [cvsEntry_symm 5 (by norm_num : (0 : ℝ) < 13 / 8) n m]
  ring

private theorem paired_abs (M : ℤ → ℤ → ℝ) (g : ℤ → ℝ) (n : ℤ) {R S : ℝ}
    (hR : ∑ m ∈ freq, |M n m| ≤ R) (hS : ∀ m ∈ freq, |g m| ≤ S)
    (hS0 : 0 ≤ S) : |pairedRow M g n| ≤ R * S := by
  unfold pairedRow
  have h := norm_sum_le freq (fun m => M n m * g m)
  simp only [Real.norm_eq_abs] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ m ∈ freq, |M n m| * S := sum_le_sum fun m hm => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hS m hm) (abs_nonneg _)
    _ = (∑ m ∈ freq, |M n m|) * S := by rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hR hS0

private theorem pi_round_error :
    |2 * Real.pi - 2 * ((archivePi : ℝ) / 2 ^ 64)| ≤ 1 / 10 ^ 18 := by
  apply abs_le.mpr
  norm_num [archivePi]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

/-- This perturbation estimate controls the actual correction numerator.
R bounds the actual entry rows and the difference rows separately. -/
theorem numerator_error_bound (E : ℤ → ℤ → ℤ) (G : ℤ → ℤ) (g r : ℤ → ℝ)
    (c : Fin 719 → ℂ) {S : ℝ} (hS : 1 / 10 ≤ S)
    (hr : ∀ n, r n = (G n : ℝ) / 2 ^ 100)
    (hG : ∀ n ∈ freq, |r n| ≤ S)
    (hdG : ∀ n ∈ freq, |g n - r n| ≤ (1 / 10 ^ 15) * S)
    (hE : ∀ n ∈ freq, ∑ m ∈ freq, |actualE n m| ≤ 1000)
    (hDiff : ∀ n ∈ freq, ∑ m ∈ freq, |actualE n m - dyadicE E n m| ≤ 1 / 10 ^ 12) :
    ‖dot (yRow c) (fun n => (g n : ℂ)) - midPair (archiveV E G) c‖ ≤
      (1 / 10 ^ 10) * (∑ n ∈ freq, ‖midCoeff c n‖) * S := by
  have hS0 : 0 ≤ S := by linarith
  have hπ : 2 * Real.pi ≤ 7 := by linarith [Real.pi_lt_d20]
  have hπ0 : 0 ≤ 2 * Real.pi := by positivity
  have hg (m : ℤ) (hm : m ∈ freq) : |g m| ≤ 2 * S := by
    have e : g m = (g m - r m) + r m := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [hdG m hm, hG m hm])
  have hEh (n : ℤ) (hn : n ∈ freq) : ∑ m ∈ freq, |dyadicE E n m| ≤ 1001 := by
    have hh : ∑ m ∈ freq, |dyadicE E n m| ≤
        (∑ m ∈ freq, |actualE n m|) + ∑ m ∈ freq, |actualE n m - dyadicE E n m| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      have e : dyadicE E n m = actualE n m - (actualE n m - dyadicE E n m) := by ring
      nth_rewrite 1 [e]
      exact abs_sub _ _
    exact hh.trans (by linarith [hE n hn, hDiff n hn])
  let P (n : ℤ) := 2 * Real.pi * pairedRow actualE g n
  let Q (n : ℤ) := (archiveV E G n : ℝ) / 2 ^ 138
  have hP (n : ℤ) (hn : n ∈ freq) : |P n| ≤ 14000 * S := by
    unfold P
    rw [abs_mul, abs_of_nonneg hπ0]
    exact (mul_le_mul hπ (paired_abs actualE g n (hE n hn) hg (by positivity))
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hPQ (n : ℤ) (hn : n ∈ freq) : |P n - Q n| ≤ (2 / 10 ^ 11) * S := by
    let old := pairedRow actualE g n
    let a := pairedRow actualE (fun m => g m - r m) n
    let b := pairedRow (fun i j => actualE i j - dyadicE E i j) r n
    let z := pairedRow (dyadicE E) r n
    have split : old = a + b + z := by
      simp only [old, a, b, z, pairedRow, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have pre : pairBeforeRounding E G n = (2 * ((archivePi : ℝ) / 2 ^ 64)) * z := by
      simp only [pairBeforeRounding, z, pairedRow, dyadicE, hr]
    let W := pairBeforeRounding E G n
    have e : P n - Q n = 2 * Real.pi * (a + b) +
        (2 * Real.pi - 2 * ((archivePi : ℝ) / 2 ^ 64)) * z + (W - Q n) := by
      change 2 * Real.pi * old - Q n = _
      rw [split, show W = _ from pre]
      ring
    have ha : |a| ≤ 1000 * ((1 / 10 ^ 15) * S) :=
      paired_abs _ _ _ (hE n hn) hdG (by positivity)
    have hb : |b| ≤ (1 / 10 ^ 12) * S :=
      paired_abs _ _ _ (hDiff n hn) hG hS0
    have hz : |z| ≤ 1001 * S := paired_abs _ _ _ (hEh n hn) hG hS0
    have hu : |W - Q n| ≤ 1 / 2 ^ 138 := archiveV_rounds E G n
    rw [e]
    calc
      _ ≤ |2 * Real.pi * (a + b)| +
          |(2 * Real.pi - 2 * ((archivePi : ℝ) / 2 ^ 64)) * z| + |W - Q n| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ 7 * (1000 * ((1 / 10 ^ 15) * S) + (1 / 10 ^ 12) * S) +
          (1 / 10 ^ 18) * (1001 * S) + 1 / 2 ^ 138 := by
        rw [abs_mul, abs_of_nonneg hπ0, abs_mul]
        exact add_le_add (add_le_add
          (mul_le_mul hπ ((abs_add_le _ _).trans (add_le_add ha hb)) (abs_nonneg _) (by norm_num))
          (mul_le_mul pi_round_error hz (abs_nonneg _) (by norm_num))) hu
      _ ≤ _ := by linarith
  rw [true_numerator, midPair, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have e (n : ℤ) : coeff c n * (P n : ℂ) -
      midCoeff c n * ((archiveV E G n : ℂ) / 2 ^ 138) =
      (coeff c n - midCoeff c n) * (P n : ℂ) + midCoeff c n * ((P n - Q n : ℝ) : ℂ) := by
    unfold Q
    push_cast
    ring
  calc
    _ ≤ ∑ n ∈ freq, ((1 / 10 ^ 10) * ‖midCoeff c n‖ * S) := by
      refine sum_le_sum fun n hn => ?_
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcoef : ‖coeff c n - midCoeff c n‖ ≤ (1 / 10 ^ 19) * ‖midCoeff c n‖ := lowCoeff_error c n
      have h0 := mul_le_mul hcoef (hP n hn) (abs_nonneg _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_left (hPQ n hn) (norm_nonneg (midCoeff c n))
      refine (add_le_add h0 h1).trans ?_
      have hh : 0 ≤ ‖midCoeff c n‖ * S := mul_nonneg (norm_nonneg _) hS0
      nlinarith only [hh]
    _ = _ := by rw [← sum_mul, ← mul_sum]

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.numerator_error_bound
