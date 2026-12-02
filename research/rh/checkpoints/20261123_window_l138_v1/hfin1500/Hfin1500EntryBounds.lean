import Hfin1500CorrectionBounds

open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds)

namespace AEGIS.Hfin1500Binding

noncomputable section
set_option maxHeartbeats 0
set_option exponentiation.threshold 600

/-- Cq is the integer coefficient rounded by the original generator. -/
def entryCq : ℤ := 1518599829415119301

def entryC : ℝ := (13 / 8) / (2 * Real.pi ^ 2)
def entryCLo : ℚ := (13 / 8) / (2 * piHi ^ 2)
def entryCHi : ℚ := (13 / 8) / (2 * piLo ^ 2)
def entryCmid : ℚ := (entryCq : ℚ) / 2 ^ 64
def entryCRad : ℚ := max |entryCmid - entryCLo| |entryCHi - entryCmid|

/-- Outward endpoints at scale 2⁻⁴⁸ give a midpoint and radius at 2⁻⁴⁹. -/
theorem midpoint_error (lo hi : ℤ) {x : ℝ}
    (hl : (lo : ℝ) / 2 ^ 48 ≤ x) (hh : x ≤ (hi : ℝ) / 2 ^ 48) :
    |x - ((lo + hi : ℤ) : ℝ) / 2 ^ 49| ≤ ((hi - lo : ℤ) : ℝ) / 2 ^ 49 := by
  apply abs_le.mpr
  push_cast
  constructor <;> linarith only [hl, hh]

theorem entryCoefficient_bounds :
    entryC ≤ (entryCHi : ℝ) ∧ |entryC - (entryCmid : ℝ)| ≤ (entryCRad : ℝ) := by
  have hp : (0 : ℝ) < (piLo : ℝ) := by norm_num [piLo]
  have h2 := pow_le_pow_left₀ hp.le pi_bounds.1.le 2
  have h3 := pow_le_pow_left₀ Real.pi_pos.le pi_bounds.2.le 2
  have hlo : (entryCLo : ℝ) ≤ entryC := by
    unfold entryCLo entryC
    push_cast
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    linarith
  have hhi : entryC ≤ (entryCHi : ℝ) := by
    unfold entryCHi entryC
    push_cast
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    linarith
  refine ⟨hhi, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hm : entryCmid - entryCLo ≤ entryCRad :=
      (le_abs_self _).trans (le_max_left _ _)
    have hc := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at hc
    linarith
  · have hm : entryCHi - entryCmid ≤ entryCRad :=
      (le_abs_self _).trans (le_max_right _ _)
    have hc := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at hc
    linarith

/-- Et in the generator. Each t and d entry is the sum of its outward
numerators, and the lower triangle fixes the quotient orientation. -/
def entryInt (t d : ℤ → ℤ) (n m : ℤ) : ℤ :=
  if n = m then d n * 2 ^ 79 else
  if m < n then entryCq * (t n - t m) * 2 ^ 15 / (n - m)
  else entryCq * (t m - t n) * 2 ^ 15 / (m - n)

theorem entryInt_symm (t d : ℤ → ℤ) (n m : ℤ) :
    entryInt t d n m = entryInt t d m n := by
  rcases lt_trichotomy n m with h | rfl | h
  · simp [entryInt, h.ne, h.ne', h, not_lt.mpr h.le]
  · rfl
  · simp [entryInt, h.ne, h.ne', h, not_lt.mpr h.le]

theorem entryInt_diag_error {M : ℕ} {t d : ℤ → ℤ} {n : ℤ} {ρD : ℝ}
    (h : |cvsEntry M (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ ρD) :
    |cvsEntry M (13 / 8) n n - (entryInt t d n n : ℝ) / 2 ^ 128| ≤ ρD := by
  rw [show (entryInt t d n n : ℝ) / 2 ^ 128 = (d n : ℝ) / 2 ^ 49 by
    simp only [entryInt]; push_cast; ring]
  exact h

private theorem entryInt_error_ordered {M : ℕ} {t d : ℤ → ℤ} {n m : ℤ}
    (hmn : m < n) {ρ T : ℝ}
    (hn : |tau M (13 / 8) n - (t n : ℝ) / 2 ^ 49| ≤ ρ)
    (hm : |tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ ρ)
    (htn : |(t n : ℝ) / 2 ^ 49| ≤ T) (htm : |(t m : ℝ) / 2 ^ 49| ≤ T) :
    |cvsEntry M (13 / 8) n m - (entryInt t d n m : ℝ) / 2 ^ 128| ≤
      2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T) /
        |(n : ℝ) - m| + 1 / 2 ^ 128 := by
  have hpos : 0 < (n : ℝ) - m := sub_pos.mpr (by exact_mod_cast hmn)
  let X : ℤ := entryCq * (t n - t m) * 2 ^ 15
  have hr := ediv_gap X (n - m) (by omega)
  have hX : (X : ℝ) / ((n - m : ℤ) : ℝ) / 2 ^ 128 =
      (entryCmid : ℝ) * ((t n : ℝ) / 2 ^ 49 - (t m : ℝ) / 2 ^ 49) / ((n : ℝ) - m) := by
    simp only [X, entryCmid]
    push_cast
    field_simp
    ring
  rw [cvsEntry_off M (by norm_num) hmn.ne', abs_of_pos hpos]
  change |entryC * ((tau M (13 / 8) n - tau M (13 / 8) m) / ((n : ℝ) - m)) -
    (entryInt t d n m : ℝ) / 2 ^ 128| ≤ _
  have he : entryInt t d n m = X / (n - m) := by simp [entryInt, hmn, hmn.ne', X]
  rw [he]
  have split :
      entryC * ((tau M (13 / 8) n - tau M (13 / 8) m) / ((n : ℝ) - m)) -
        ((X / (n - m) : ℤ) : ℝ) / 2 ^ 128 =
      (entryC * (tau M (13 / 8) n - tau M (13 / 8) m) -
        (entryCmid : ℝ) * ((t n : ℝ) / 2 ^ 49 - (t m : ℝ) / 2 ^ 49)) / ((n : ℝ) - m) +
      ((X : ℝ) / ((n - m : ℤ) : ℝ) - ((X / (n - m) : ℤ) : ℝ)) / 2 ^ 128 := by
    rw [sub_div ((X : ℝ) / _), hX]
    ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have e : entryC * (tau M (13 / 8) n - tau M (13 / 8) m) -
        (entryCmid : ℝ) * ((t n : ℝ) / 2 ^ 49 - (t m : ℝ) / 2 ^ 49) =
      entryC * ((tau M (13 / 8) n - (t n : ℝ) / 2 ^ 49) -
        (tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49)) +
      (entryC - (entryCmid : ℝ)) * ((t n : ℝ) / 2 ^ 49 - (t m : ℝ) / 2 ^ 49) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have hC0 : 0 ≤ entryC := by unfold entryC; positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hC0]
    have hρ := (abs_sub (tau M (13 / 8) n - (t n : ℝ) / 2 ^ 49)
      (tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49)).trans (add_le_add hn hm)
    have hT := (abs_sub ((t n : ℝ) / 2 ^ 49) ((t m : ℝ) / 2 ^ 49)).trans (add_le_add htn htm)
    have hcu := hC0.trans entryCoefficient_bounds.1
    have hRad := (abs_nonneg _).trans entryCoefficient_bounds.2
    exact (add_le_add
      (mul_le_mul entryCoefficient_bounds.1 hρ (abs_nonneg _) hcu)
      (mul_le_mul entryCoefficient_bounds.2 hT (abs_nonneg _) hRad)).trans_eq (by ring)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]
    exact div_le_div_of_nonneg_right hr (by positivity)

/-- Exact data-dependent off-diagonal perturbation budget for the integrally
rounded entries used by the Gram certificate. -/
theorem entryInt_off_error {M : ℕ} {t d : ℤ → ℤ} {n m : ℤ}
    (hne : n ≠ m) {ρ T : ℝ}
    (hn : |tau M (13 / 8) n - (t n : ℝ) / 2 ^ 49| ≤ ρ)
    (hm : |tau M (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ ρ)
    (htn : |(t n : ℝ) / 2 ^ 49| ≤ T) (htm : |(t m : ℝ) / 2 ^ 49| ≤ T) :
    |cvsEntry M (13 / 8) n m - (entryInt t d n m : ℝ) / 2 ^ 128| ≤
      2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T) /
        |(n : ℝ) - m| + 1 / 2 ^ 128 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [cvsEntry_symm M (by norm_num) n m, entryInt_symm t d n m, abs_sub_comm (n : ℝ) (m : ℝ)]
    exact entryInt_error_ordered h hm hn htm htn
  · exact entryInt_error_ordered h hn hm htn htm

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.midpoint_error
#print axioms AEGIS.Hfin1500Binding.entryCoefficient_bounds
#print axioms AEGIS.Hfin1500Binding.entryInt_diag_error
#print axioms AEGIS.Hfin1500Binding.entryInt_off_error
