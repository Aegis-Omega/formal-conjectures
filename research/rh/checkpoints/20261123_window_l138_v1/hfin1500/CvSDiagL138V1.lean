import CvSDiagL138ZeroFastV1

open Finset
open AEGIS.CvSArchSourceV1 AEGIS.CvSDigammaSeriesV1 AEGIS.CvSRowTailV1
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSQuadV1 AEGIS.CvSArchDiagV1
open AEGIS.CvSNodeL138V1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSHplusBoundsV1 (ppw_zero)
open AEGIS.CvSTraceM4SlackV1 (ppw_three)
open AEGIS.CvSDiagL138ZeroSampleV1
open AEGIS.CvSHplusK1200V1
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds cw rdn rup)
open AEGIS.CvSTauPrimeL12V1
open AEGIS.CvSPrimeFiveV1

namespace AEGIS.CvSDiagL138V1
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def omegaAt (n : ℤ) : ℝ := 2 * Real.pi * n / (13 / 8)

noncomputable def primeDiag (n : ℤ) : ℝ :=
  (13 / 8) * (ppw 1 * (1 - Real.log 2 / (13 / 8)) * Real.cos (omegaAt n * Real.log 2) +
    ppw 2 * (1 - Real.log 3 / (13 / 8)) * Real.cos (omegaAt n * Real.log 3) +
    ppw 3 * (1 - (2 * Real.log 2) / (13 / 8)) * Real.cos (omegaAt n * (2 * Real.log 2)) +
    ppw 4 * (1 - Real.log 5 / (13 / 8)) * Real.cos (omegaAt n * Real.log 5))

/-- The diagonal formula with all four prime-power contributions at width 13/8. -/
theorem cvsEntry_diag_eq {M : ℕ} (hM : 5 ≤ M) (n : ℤ) :
    cvsEntry M (13 / 8) n n =
      (13 / 8) * hplus (omegaAt n) + 2 * Dser (omegaAt n) - primeDiag n := by
  have hL : (0 : ℝ) < 13 / 8 := by norm_num
  rw [cvsEntry, hplus_cosB_diag hL n]
  simp only [blockFn_diag hL n]
  have hz : ∀ j ∈ range M, j ∉ range 5 → ppw j *
      (Real.pi * ((13 / 8) * diagProfile (13 / 8) n (min |Real.log ((j + 1 : ℕ) : ℝ)| (13 / 8)))) = 0 := by
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    have h := node_big hj
    simp only [node] at h
    rw [h, diagProfile]
    simp
  rw [← sum_subset (range_mono hM) hz]
  have h1 : min |Real.log ((1 + 1 : ℕ) : ℝ)| (13 / 8 : ℝ) = Real.log 2 := node_one
  have h2 : min |Real.log ((2 + 1 : ℕ) : ℝ)| (13 / 8 : ℝ) = Real.log 3 := node_two
  have h3 : min |Real.log ((3 + 1 : ℕ) : ℝ)| (13 / 8 : ℝ) = 2 * Real.log 2 := node_three
  have h4 : min |Real.log ((4 + 1 : ℕ) : ℝ)| (13 / 8 : ℝ) = Real.log 5 := node_four
  simp only [sum_range_succ, sum_range_zero, ppw_zero, zero_mul, zero_add, h1, h2, h3, h4]
  simp only [diagProfile, Dser, primeDiag, omegaAt]
  field_simp
  ring

def primeLo (n : ℕ) (wl wh xl xh : ℚ) : ℚ :=
  let a := (13 / 8) * wl * (1 - xh / (13 / 8))
  let b := (13 / 8) * wh * (1 - xl / (13 / 8))
  let s := sinPiLo (16 * n * xl / 13 + 1 / 2) (16 * n * xh / 13 + 1 / 2)
  min (a * s) (b * s)

def primeHi (n : ℕ) (wl wh xl xh : ℚ) : ℚ :=
  let a := (13 / 8) * wl * (1 - xh / (13 / 8))
  let b := (13 / 8) * wh * (1 - xl / (13 / 8))
  let s := sinPiHi (16 * n * xl / 13 + 1 / 2) (16 * n * xh / 13 + 1 / 2)
  max (a * s) (b * s)

theorem prime_box (n : ℕ) {w x : ℝ} {wl wh xl xh : ℚ}
    (hwL : (wl : ℝ) ≤ w) (hwH : w ≤ wh) (hxL : (xl : ℝ) ≤ x) (hxH : x ≤ xh)
    (hw0 : 0 ≤ wl) (hc0 : 0 ≤ 1 - xh / (13 / 8))
    (hSin : |thLo (16 * n * xl / 13 + 1 / 2)| ≤ 2) :
    (primeLo n wl wh xl xh : ℝ) ≤ (13 / 8) * (w * (1 - x / (13 / 8))) *
      Real.cos (omegaAt n * x) ∧
    (13 / 8) * (w * (1 - x / (13 / 8))) * Real.cos (omegaAt n * x) ≤
      (primeHi n wl wh xl xh : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h := product_box hwL hwH hxL hxH hw0 hc0
  have hargL : (((16 * (n : ℚ) * xl / 13 + 1 / 2) : ℚ) : ℝ) ≤ 16 * n * x / 13 + 1 / 2 := by
    push_cast
    gcongr
  have hargH : 16 * (n : ℝ) * x / 13 + 1 / 2 ≤ (((16 * (n : ℚ) * xh / 13 + 1 / 2) : ℚ) : ℝ) := by
    push_cast
    gcongr
  have hs := sinPi_bounds hargL hargH hSin
  have hc : Real.cos (omegaAt n * x) = Real.sin (Real.pi * (16 * n * x / 13 + 1 / 2)) := by
    rw [← Real.sin_add_pi_div_two]
    congr 1
    unfold omegaAt
    push_cast
    ring
  have h0 : (0 : ℝ) ≤ (((13 / 8 * wl * (1 - xh / (13 / 8))) : ℚ) : ℝ) := by
    exact_mod_cast (show (0 : ℚ) ≤ 13 / 8 * wl * (1 - xh / (13 / 8)) by positivity)
  rw [hc]
  unfold primeLo primeHi
  push_cast at h h0 ⊢
  exact ⟨mul_lo h0 h.1 h.2 hs.1, mul_hi h0 h.1 h.2 hs.2⟩

end AEGIS.CvSDiagL138V1

#print axioms AEGIS.CvSDiagL138V1.cvsEntry_diag_eq
