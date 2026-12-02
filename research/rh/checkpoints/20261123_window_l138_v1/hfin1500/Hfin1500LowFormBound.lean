import Hfin1500EntryRows
import Hfin1500MatrixScale
import CvSRelRowAlgebraV1

open Finset
open scoped ComplexConjugate
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSRowTailV1
open AEGIS.CvSMomentBasisV1 AEGIS.CvSRelRowAlgebraV1

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

/-- `√(Σ_F |v_n|²)`. -/
private def nrm (v : ℤ → ℂ) : ℝ := √(∑ n ∈ freq, ‖v n‖ ^ 2)

private theorem nrm_nonneg (v : ℤ → ℂ) : 0 ≤ nrm v := Real.sqrt_nonneg _

private theorem nrm_sq (v : ℤ → ℂ) : nrm v * nrm v = ∑ n ∈ freq, ‖v n‖ ^ 2 :=
  Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- The Schur test for a bilinear form, unsquared. -/
private theorem bilin_le (X e : ℤ → ℤ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ n ∈ freq, ∀ m ∈ freq, |X n m| ≤ e n m) (hsym : ∀ n ∈ freq, ∀ m ∈ freq, e n m = e m n)
    (hrow : ∀ n ∈ freq, ∑ m ∈ freq, e n m ≤ R) (x y : ℤ → ℂ) :
    ‖∑ n ∈ freq, ∑ m ∈ freq, x n * conj (y m) * (X n m : ℂ)‖ ≤ R * nrm x * nrm y := by
  have h := schur_bilin freq X e hX hsym hrow x y
  have hA : 0 ≤ ∑ n ∈ freq, ‖x n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ n ∈ freq, ‖y n‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have e : R * nrm x * nrm y = √(R ^ 2 * ((∑ n ∈ freq, ‖x n‖ ^ 2) * ∑ m ∈ freq, ‖y m‖ ^ 2)) := by
    rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR, Real.sqrt_mul hA, nrm, nrm, mul_assoc]
  rw [e]
  exact Real.le_sqrt_of_sq_le h

/-- A pointwise relative bound gives the same bound on `nrm`. -/
private theorem nrm_le_of {v w : ℤ → ℂ} {k : ℝ} (hk : 0 ≤ k) (h : ∀ n ∈ freq, ‖v n‖ ≤ k * ‖w n‖) :
    nrm v ≤ k * nrm w := by
  have hs : ∑ n ∈ freq, ‖v n‖ ^ 2 ≤ k ^ 2 * ∑ n ∈ freq, ‖w n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have := h n hn
    have := norm_nonneg (v n)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h n hn) 2
  rw [nrm, nrm, ← Real.sqrt_sq hk, ← Real.sqrt_mul (sq_nonneg k)]
  exact Real.sqrt_le_sqrt hs


private theorem budget_sum (R A θ N : ℝ) :
    -(R * N * N) + -(A * N * (θ * N)) + -(A * (θ * N) * ((1 + θ) * N)) =
      -((R + A * (2 * θ + θ ^ 2)) * (N * N)) := by ring

private def actualCoeff (c : Fin 719 → ℂ) : ℤ → ℂ :=
  lowCoeff (13 / 8) (fun i => sinSqSupport (center i)) (fun i => sinSqWeight (center i)) c

private theorem midpoint_lowForm_of_row_sums (t d : ℤ → ℤ) (c : Fin 719 → ℂ) (RE RA : ℝ)
    (hDh : ∀ n ∈ freq, ∑ m ∈ freq,
      |cvsEntry 5 (13 / 8) n m - (entryInt t d n m : ℝ) / 2 ^ 128| ≤ RE)
    (hRA : ∀ n ∈ freq, ∑ m ∈ freq, |cvsEntry 5 (13 / 8) n m| ≤ RA) :
    let θ : ℝ := 1 / 10 ^ 19
    (midQuad (entryInt t d) c).re -
      (RE + RA * (2 * θ + θ ^ 2)) * (∑ n ∈ freq, ‖midCoeff c n‖ ^ 2) ≤
      lowForm 5 center c := by
  let θ : ℝ := 1 / 10 ^ 19
  change _ - (RE + RA * (2 * θ + θ ^ 2)) * _ ≤ _
  unfold lowForm midQuad
  rw [lowFreq_eq_freq]
  change _ ≤ (∑ n ∈ freq, ∑ m ∈ freq,
    actualCoeff c n * conj (actualCoeff c m) * (cvsEntry 5 (13 / 8) n m : ℂ)).re
  set a := actualCoeff c
  set b := midCoeff c
  set e : ℤ → ℂ := fun n => a n - b n
  set E : ℤ → ℤ → ℝ := cvsEntry 5 (13 / 8)
  set Eh : ℤ → ℤ → ℝ := fun n m => (entryInt t d n m : ℝ) / 2 ^ 128
  have hE (n m : ℤ) : E n m = E m n := cvsEntry_symm 5 (by norm_num) n m
  change (∀ n ∈ freq, ∑ m ∈ freq, |E n m - Eh n m| ≤ RE) at hDh
  change (∀ n ∈ freq, ∑ m ∈ freq, |E n m| ≤ RA) at hRA
  have hf0 : (0 : ℤ) ∈ freq := by simp [freq]
  have hRE : 0 ≤ RE := (sum_nonneg fun _ _ => abs_nonneg _).trans (hDh 0 hf0)
  have hRA0 : 0 ≤ RA := (sum_nonneg fun _ _ => abs_nonneg _).trans (hRA 0 hf0)
  have θ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have he (n : ℤ) : ‖e n‖ ≤ θ * ‖b n‖ := lowCoeff_error c n
  have ha (n : ℤ) : ‖a n‖ ≤ (1 + θ) * ‖b n‖ := by
    have ee : a n = b n + e n := by dsimp [e]; ring
    rw [ee]
    refine (norm_add_le _ _).trans ?_
    linarith only [he n]
  have hne := nrm_le_of θ0 (fun n _ => he n)
  have hna := nrm_le_of (by positivity : 0 ≤ 1 + θ) (fun n _ => ha n)
  have split : ∑ n ∈ freq, ∑ m ∈ freq, a n * conj (a m) * (E n m : ℂ) =
      (∑ n ∈ freq, ∑ m ∈ freq, b n * conj (b m) * (Eh n m : ℂ)) +
      (∑ n ∈ freq, ∑ m ∈ freq, b n * conj (b m) * ((E n m - Eh n m : ℝ) : ℂ)) +
      (∑ n ∈ freq, ∑ m ∈ freq, b n * conj (e m) * (E n m : ℂ)) +
      (∑ n ∈ freq, ∑ m ∈ freq, e n * conj (a m) * (E n m : ℂ)) := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    simp only [e, map_sub]
    push_cast
    ring
  have res1 := bilin_le (fun n m => E n m - Eh n m) (fun n m => |E n m - Eh n m|)
    hRE (fun _ _ _ _ => le_rfl) (by
      intro n _ m _
      rw [hE n m]
      simp only [Eh, entryInt_symm t d n m]) hDh b b
  have res2 := bilin_le E (fun n m => |E n m|) hRA0
    (fun _ _ _ _ => le_rfl) (fun n _ m _ => congrArg abs (hE n m)) hRA b e
  have res3 := bilin_le E (fun n m => |E n m|) hRA0
    (fun _ _ _ _ => le_rfl) (fun n _ m _ => congrArg abs (hE n m)) hRA e a
  have er2 : RA * nrm b * nrm e ≤ RA * nrm b * (θ * nrm b) :=
    mul_le_mul_of_nonneg_left hne (mul_nonneg hRA0 (nrm_nonneg _))
  have er3 : RA * nrm e * nrm a ≤ RA * (θ * nrm b) * ((1 + θ) * nrm b) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hne hRA0) hna (nrm_nonneg _)
      (mul_nonneg hRA0 (mul_nonneg θ0 (nrm_nonneg _)))
  rw [split, ← nrm_sq b]
  simp only [Eh, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp only [Complex.add_re]
  have reLower (z : ℂ) : -‖z‖ ≤ z.re := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have l1 := (neg_le_neg res1).trans (reLower _)
  have l2 := (neg_le_neg (res2.trans er2)).trans (reLower _)
  have l3 := (neg_le_neg (res3.trans er3)).trans (reLower _)
  simp only [Eh] at l1
  have hsum := add_le_add (add_le_add l1 l2) l3
  rw [budget_sum] at hsum
  let Qm := (∑ n ∈ freq, ∑ m ∈ freq,
    b n * conj (b m) * ((entryInt t d n m : ℂ) / 2 ^ 128)).re
  simpa only [Qm, sub_eq_add_neg, add_assoc] using add_le_add (le_rfl : Qm ≤ Qm) hsum

/-- The archive's low quadratic, reduced by the perturbation allowance,
bounds the exact low form appearing in the shared Brow. -/
theorem midpoint_lowForm_lower (t d : ℤ → ℤ) (c : Fin 719 → ℂ) (ρ T ρD D : ℝ)
    (ht : ∀ m ∈ freq, |tau 5 (13 / 8) m - (t m : ℝ) / 2 ^ 49| ≤ ρ)
    (htmax : ∀ m ∈ freq, |(t m : ℝ) / 2 ^ 49| ≤ T)
    (hd : ∀ n ∈ freq, |cvsEntry 5 (13 / 8) n n - (d n : ℝ) / 2 ^ 49| ≤ ρD)
    (hD : ∀ n ∈ freq, |(d n : ℝ) / 2 ^ 49| ≤ D) :
    let RE := ρD + 2 * ((entryCHi : ℝ) * ρ + (entryCRad : ℝ) * T) *
      (2 * (harmonic 360 : ℝ)) + 720 / 2 ^ 128
    let RA := D + ρD + 2 * (entryCHi : ℝ) * T * (2 * (harmonic 360 : ℝ)) + RE
    let θ : ℝ := 1 / 10 ^ 19
    (midQuad (entryInt t d) c).re -
      (RE + RA * (2 * θ + θ ^ 2)) * (∑ n ∈ freq, ‖midCoeff c n‖ ^ 2) ≤
      lowForm 5 center c := by
  exact midpoint_lowForm_of_row_sums t d c _ _
    (fun n hn => entryInt_row_error hn ht htmax (hd n hn))
    (fun n hn => entryActual_row_abs hn ht htmax (hd n hn) (hD n hn))

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.midpoint_lowForm_lower
