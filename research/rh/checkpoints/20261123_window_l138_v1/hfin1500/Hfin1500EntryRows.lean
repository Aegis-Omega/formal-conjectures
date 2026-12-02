import Hfin1500EntryBounds
import CvSRelRowHarmV1

open Finset
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1
open AEGIS.CvSRelRowHarmV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

private theorem harmonic_step (a k : ℕ) :
    (harmonic (a + k) : ℝ) = (harmonic a : ℝ) +
      ∑ j ∈ range k, ((a + j + 1 : ℕ) : ℝ)⁻¹ := by
  simp only [harmonic]
  push_cast
  simpa only [Nat.cast_add, Nat.cast_one] using sum_range_add (fun i : ℕ => ((i + 1 : ℕ) : ℝ)⁻¹) a k

private theorem harmonic_balanced (a b : ℕ) (h : a + b = 720) :
    (harmonic a : ℝ) + harmonic b ≤ 2 * (harmonic 360 : ℝ) := by
  have ordered (x y : ℕ) (hx : x ≤ 360) (hxy : x + y = 720) :
      (harmonic x : ℝ) + harmonic y ≤ 2 * (harmonic 360 : ℝ) := by
    let k := 360 - x
    have hL : x + k = 360 := by omega
    have hR : 360 + k = y := by omega
    have ha := harmonic_step x k
    have hb := harmonic_step 360 k
    rw [hL] at ha
    rw [hR] at hb
    have hc : (∑ j ∈ range k, ((360 + j + 1 : ℕ) : ℝ)⁻¹) ≤
        ∑ j ∈ range k, ((x + j + 1 : ℕ) : ℝ)⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      exact inv_anti₀ (by positivity) (by exact_mod_cast (show x + j + 1 ≤ 360 + j + 1 by omega))
    linarith only [ha, hb, hc]
  by_cases ha : a ≤ 360
  · exact ordered a b ha h
  · rw [add_comm]
    exact ordered b a (by omega) (by omega)

private theorem inverseRow (n : ℤ) (hn : n ∈ freq) :
    (∑ m ∈ freq.erase n, (1 : ℝ) / |(n : ℝ) - m|) ≤ 2 * (harmonic 360 : ℝ) := by
  have hI := mem_Icc.mp hn
  let a := (n + 360).toNat
  let b := (360 - n).toNat
  have ha : (a : ℤ) = n + 360 := Int.toNat_of_nonneg (by omega)
  have hb : (b : ℤ) = 360 - n := Int.toNat_of_nonneg (by omega)
  have hab : a + b = 720 := by omega
  apply (inv_sum_le n (freq.erase n) a b ?_).trans (harmonic_balanced a b hab)
  intro m hm
  obtain ⟨hneq, hm⟩ := mem_erase.mp hm
  have hJ := mem_Icc.mp hm
  exact ⟨hneq, by omega, by omega⟩

/-- RE is the actual maximum absolute row-sum allowance used by the integer
generator, including the full 720 off-diagonal rounding errors. -/
theorem entryInt_row_error {M : ℕ} {t d : ℤ → ℤ} {n : ℤ} (hn : n ∈ freq) {ρ T ρD : ℝ}
    (ht : ∀ m ∈ freq, |tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ ρ)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ T)
    (hd : |cvsEntry M (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ ρD) :
    (∑ m ∈ freq, |cvsEntry M (13 / 8) n m - (entryInt t d n m : ℝ) / 2 ^ 128|) ≤
      ρD + 2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T) *
        (2 * (harmonic 360 : ℝ)) + 720 / 2 ^ 128 := by
  let a : ℝ := 2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T)
  have ha : 0 ≤ a := by
    have hC : 0 ≤ entryC := by unfold entryC; positivity
    have hChi := hC.trans entryCoefficient_bounds.1
    have hRad := (abs_nonneg _).trans entryCoefficient_bounds.2
    have hρ := (abs_nonneg _).trans (ht n hn)
    have hT := (abs_nonneg _).trans (htmax n hn)
    dsimp [a]
    positivity
  rw [← add_sum_erase freq _ hn]
  have hrow :
      (∑ m ∈ freq.erase n, |cvsEntry M (13 / 8) n m - (entryInt t d n m : ℝ) / 2 ^ 128|) ≤
        ∑ m ∈ freq.erase n, (a * (1 / |(n : ℝ) - m|) + 1 / 2 ^ 128) := by
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp hm
    rw [mul_one_div]
    exact entryInt_off_error hne.symm (ht n hn) (ht m hmem) (htmax n hn) (htmax m hmem)
  have hc : (freq.erase n).card = 720 := by
    rw [card_erase_of_mem hn]
    decide +kernel
  simp only [sum_add_distrib, ← mul_sum, sum_const, hc, nsmul_eq_mul] at hrow
  have harm := mul_le_mul_of_nonneg_left (inverseRow n hn) ha
  have he := entryInt_diag_error (t := t) (d := d) hd
  change _ ≤ ρD + a * (2 * (harmonic 360 : ℝ)) + 720 / 2 ^ 128
  rw [show ((720 : ℕ) : ℝ) * (1 / 2 ^ 128) = 720 / 2 ^ 128 by norm_num] at hrow
  simpa only [add_assoc] using add_le_add he (hrow.trans (add_le_add harm le_rfl))

/-- RA in the generator bounds absolute row sums of the actual low matrix. -/
theorem entryActual_row_abs {M : ℕ} {t d : ℤ → ℤ} {n : ℤ} (hn : n ∈ freq) {ρ T ρD D : ℝ}
    (ht : ∀ m ∈ freq, |tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ ρ)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ T)
    (hd : |cvsEntry M (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ ρD)
    (hD : |(d n : ℝ) / 2 ^ 49| ≤ D) :
    let H := 2 * (harmonic 360 : ℝ)
    let RE := ρD + 2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T) * H + 720 / 2 ^ 128
    (∑ m ∈ freq, |cvsEntry M (13 / 8) n m|) ≤ D + ρD + 2 * (entryCHi : ℝ) * T * H + RE := by
  dsimp only
  have hC : 0 ≤ entryC := by unfold entryC; positivity
  have hChi := hC.trans entryCoefficient_bounds.1
  have hRad := (abs_nonneg _).trans entryCoefficient_bounds.2
  have hρ := (abs_nonneg _).trans (ht n hn)
  have hT := (abs_nonneg _).trans (htmax n hn)
  have hρD := (abs_nonneg _).trans hd
  have hτ (m : ℤ) (hm : m ∈ freq) : |tau M (13 / 8) m| ≤ T + ρ := by
    have h := (abs_sub_abs_le_abs_sub (tau M (13 / 8) m) ((t m : ℝ) / 2 ^ 49)).trans (ht m hm)
    linarith only [h, htmax m hm]
  have hdiag : |cvsEntry M (13 / 8) n n| ≤ D + ρD := by
    have h := (abs_sub_abs_le_abs_sub (cvsEntry M (13 / 8) n n)
      ((d n : ℝ) / 2 ^ 49)).trans hd
    linarith only [h, hD]
  let k := 2 * (entryCHi : ℝ) * (T + ρ)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hrow :
      (∑ m ∈ freq.erase n, |cvsEntry M (13 / 8) n m|) ≤
        ∑ m ∈ freq.erase n, k * (1 / |(n : ℝ) - m|) := by
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hne, hmem⟩ := mem_erase.mp hm
    rw [cvsEntry_off M (by norm_num) hne.symm]
    change |entryC * _| ≤ _
    rw [abs_mul, abs_of_nonneg hC, abs_div, mul_one_div, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    have hh := (abs_sub (tau M (13 / 8) n) (tau M (13 / 8) m)).trans
      (add_le_add (hτ n hn) (hτ m hmem))
    exact (mul_le_mul entryCoefficient_bounds.1 hh (abs_nonneg _) hChi).trans_eq (by dsimp [k]; ring)
  rw [← mul_sum] at hrow
  have hone := (hrow.trans (mul_le_mul_of_nonneg_left (inverseRow n hn) hk))
  rw [← add_sum_erase freq _ hn]
  refine (add_le_add hdiag hone).trans ?_
  have H0 : 0 ≤ 2 * (harmonic 360 : ℝ) :=
    (sum_nonneg fun _ _ => by positivity).trans (inverseRow n hn)
  have hplus : 0 ≤ 2 * ((entryCRad : ℝ) * T) * (2 * (harmonic 360 : ℝ)) := by positivity
  dsimp [k]
  nlinarith only [hρD, hplus, show (0 : ℝ) ≤ 720 / 2 ^ 128 by positivity]

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.entryInt_row_error
#print axioms AEGIS.Hfin1500Binding.entryActual_row_abs
