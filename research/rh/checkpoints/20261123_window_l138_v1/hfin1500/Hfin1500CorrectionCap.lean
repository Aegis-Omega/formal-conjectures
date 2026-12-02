import Hfin1500NumeratorError
import Mathlib.Algebra.Order.Chebyshev

open Finset AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1 AEGIS.CvSRelRowHarmV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

private def mass (c : Fin 719 → ℂ) : ℝ := ∑ n ∈ freq, ‖midCoeff c n‖

private theorem mass_sq (c : Fin 719 → ℂ) : mass c ^ 2 ≤ 721 * energyMid c := by
  unfold mass energyMid
  have hc : freq.card = 721 := by decide +kernel
  simpa only [hc, Nat.cast_ofNat] using
    (sq_sum_le_card_mul_sum_sq (s := freq) (f := fun n => ‖midCoeff c n‖))

private theorem abs_le_sqrt_sum (r : ℤ → ℝ) {n : ℤ} (hn : n ∈ freq) :
    |r n| ≤ √(∑ m ∈ freq, r m ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (fun m _ => sq_nonneg (r m)) hn

private theorem component_cap (c : Fin 719 → ℂ) (z : ℂ) {A : ℝ} (hA : 1 / 100 ≤ A)
    (hz : ‖z‖ ≤ (1 / 10 ^ 10) * mass c * √A) :
    (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A)) * ‖z‖ ^ 2 ≤ capIn / 2 * energyMid c := by
  have ha : 0 < A := by linarith
  have F0 : 0 ≤ (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A) : ℝ) := by positivity
  have he : 0 ≤ energyMid c := sum_nonneg fun _ _ => sq_nonneg _
  let k : ℝ := (1001 / (1 - 1 / 10 ^ 15) ^ 2) * (1 / 10 ^ 10) ^ 2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  calc
    _ ≤ (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A)) * ((1 / 10 ^ 10) * mass c * √A) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) F0
    _ = k * mass c ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha.le]
      dsimp [k]
      field_simp
    _ ≤ k * (721 * energyMid c) := mul_le_mul_of_nonneg_left (mass_sq c) hk
    _ = (k * 721) * energyMid c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [k, capIn]) he

private theorem archiveA0_ge : 1 / 100 ≤ A0 := by rw [archive_norms.1]; norm_num [archiveA0]
private theorem archiveA1_ge : 1 / 100 ≤ A1 := by rw [archive_norms.2]; norm_num [archiveA1]

theorem correction_le_of_row_bounds (E : ℤ → ℤ → ℤ) (c : Fin 719 → ℂ)
    (hE : ∀ n ∈ freq, ∑ m ∈ freq, |cvsEntry 5 (13 / 8) n m| ≤ 1000)
    (hDiff : ∀ n ∈ freq, ∑ m ∈ freq, |cvsEntry 5 (13 / 8) n m - (E n m : ℝ) / 2 ^ 128|
      ≤ 1 / 10 ^ 12) :
    correctionError E c ≤ capIn * energyMid c := by
  have hb0 : ∀ n ∈ freq, |t0 n| ≤ √A0 := fun n hn => abs_le_sqrt_sum t0 hn
  have hb1 : ∀ n ∈ freq, |t1 n| ≤ √A1 := fun n hn => abs_le_sqrt_sum t1 hn
  have p0 := numerator_error_bound E archiveG0 g0 t0 c
    (Real.le_sqrt_of_sq_le (by norm_num; exact archiveA0_ge)) (fun _ => rfl) hb0
    (fun n hn => (reciprocal_error_zero hn).trans
      (mul_le_mul_of_nonneg_left (hb0 n hn) (by positivity))) hE hDiff
  have p1 := numerator_error_bound E archiveG1 g1 t1 c
    (Real.le_sqrt_of_sq_le (by norm_num; exact archiveA1_ge)) (fun n => by
      unfold t1 t0 archiveG1
      push_cast
      ring) hb1
    (fun n hn => (reciprocal_error_one hn).trans
      (mul_le_mul_of_nonneg_left (hb1 n hn) (by positivity))) hE hDiff
  unfold correctionError
  have h0 := component_cap c _ archiveA0_ge p0
  have h1 := component_cap c _ archiveA1_ge p1
  exact (add_le_add h0 h1).trans_eq (by ring)

private theorem H360_coarse : (harmonic 360 : ℝ) ≤ 7 := by
  have hd : hupN 360 = 119252812921722682023 := by decide +kernel
  have hh := harmonic_le_hup 360
  rw [hd] at hh
  exact hh.trans (by norm_num)

private def rho : ℝ := 30 / 2 ^ 49
private def tmax : ℝ := 9659839763251539 / 2 ^ 49
private def rhoD : ℝ := 18 / 2 ^ 49
private def dmax : ℝ := 5671392523127411 / 2 ^ 49

private theorem entryRE_coarse (H : ℝ) (hH : H ≤ 7) :
    rhoD + 2 * ((entryCHi : ℝ) * rho + (entryCRad : ℝ) * tmax) * (2 * H) + 720 / 2 ^ 128
      ≤ 1 / 10 ^ 12 := by
  norm_num [rho, tmax, rhoD, entryCHi, entryCRad, entryCmid, entryCLo, entryCq,
    AEGIS.CvSTauL12V1.piLo, AEGIS.CvSTauL12V1.piHi]
  linarith

/-- The correction allowance follows from the actual tau and diagonal boxes
used by the low form. No bound on the final Gram gap is an input. -/
theorem correctionError_le_capIn (t d : ℤ → ℤ) (c : Fin 719 → ℂ)
    (ht : ∀ m ∈ freq, |tau 5 (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ 30 / 2 ^ 49)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ 9659839763251539 / 2 ^ 49)
    (hd : ∀ n ∈ freq, |cvsEntry 5 (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ 18 / 2 ^ 49)
    (hD : ∀ n ∈ freq, |(d n : ℝ) / 2 ^ 49| ≤ 5671392523127411 / 2 ^ 49) :
    correctionError (entryInt t d) c ≤ capIn * energyMid c := by
  have re := entryRE_coarse (harmonic 360 : ℝ) H360_coarse
  apply correction_le_of_row_bounds
  · intro n hn
    have row := entryActual_row_abs hn ht htmax (hd n hn) (hD n hn)
    change _ ≤ dmax + rhoD + 2 * (entryCHi : ℝ) * tmax * (2 * (harmonic 360 : ℝ)) +
      (rhoD + 2 * ((entryCHi : ℝ) * rho + (entryCRad : ℝ) * tmax) *
        (2 * (harmonic 360 : ℝ)) + 720 / 2 ^ 128) at row
    refine row.trans ?_
    have lin (H R : ℝ) (hH : H ≤ 7) (hR : R ≤ 1 / 10 ^ 12) :
        dmax + rhoD + 2 * (entryCHi : ℝ) * tmax * (2 * H) + R ≤ 1000 := by
      norm_num [dmax, rhoD, tmax, entryCHi, AEGIS.CvSTauL12V1.piLo]
      linarith
    exact lin _ _ H360_coarse re
  · intro n hn
    exact (entryInt_row_error hn ht htmax (hd n hn)).trans re

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.correctionError_le_capIn
