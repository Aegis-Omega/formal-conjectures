import CvSDiagL138V1

open Finset
open AEGIS.RHKreinZetaBridgeV3 (ppw)
open AEGIS.CvSArchSourceV1 AEGIS.CvSRowTailV1 AEGIS.CvSLowBlockMatrixV1
open AEGIS.CvSDiagL138ZeroSampleV1 AEGIS.CvSHplusK1200V1
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds cw rdn rup)
open AEGIS.CvSTauPrimeL12V1 AEGIS.CvSPrimeFiveV1

namespace AEGIS.CvSDiagL138V1
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def qLo : ℚ := (16 * piLo / 13)^2
private def qHi : ℚ := (16 * piHi / 13)^2

private def pLo (p : ℕ) := match p with
  | 0 => primeLo 1 w2Lo w2Hi l2Lo l2Hi
  | 1 => primeLo 1 w3Lo w3Hi l3Lo l3Hi
  | 2 => primeLo 1 l2Lo l2Hi (2 * l2Lo) (2 * l2Hi)
  | _ => primeLo 1 w5Lo w5Hi l5Lo l5Hi

private def pHi (p : ℕ) := match p with
  | 0 => primeHi 1 w2Lo w2Hi l2Lo l2Hi
  | 1 => primeHi 1 w3Lo w3Hi l3Lo l3Hi
  | 2 => primeHi 1 l2Lo l2Hi (2 * l2Lo) (2 * l2Hi)
  | _ => primeHi 1 w5Lo w5Hi l5Lo l5Hi

private def pLower := pLo 0 + pLo 1 + pLo 2 + pLo 3
private def pUpper := pHi 0 + pHi 1 + pHi 2 + pHi 3

private theorem p_bounds : (pLower : ℝ) ≤ primeDiag 1 ∧ primeDiag 1 ≤ pUpper := by
  have hw4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by
    rw [AEGIS.CvSTraceM4SlackV1.ppw_three]
    exact log2_bounds
  have hx4l : ((2 * l2Lo : ℚ) : ℝ) ≤ 2 * Real.log 2 := by
    push_cast
    linarith [log2_bounds.1]
  have hx4h : 2 * Real.log 2 ≤ ((2 * l2Hi : ℚ) : ℝ) := by
    push_cast
    linarith [log2_bounds.2]
  have h2 := prime_box 1 w2_bounds.1 w2_bounds.2 log2_bounds.1 log2_bounds.2
    (by norm_num [w2Lo, l2Lo, s2Lo]) (by norm_num [l2Hi]) (by decide +kernel)
  have h3 := prime_box 1 w3_bounds.1 w3_bounds.2 log3_bounds.1 log3_bounds.2
    (by norm_num [w3Lo, l3Lo, s3Lo]) (by norm_num [l3Hi]) (by decide +kernel)
  have h4 := prime_box 1 hw4.1 hw4.2 hx4l hx4h
    (by norm_num [l2Lo]) (by norm_num [l2Hi]) (by decide +kernel)
  have h5 := prime_box 1 w5_bounds.1 w5_bounds.2 log5_bounds.1 log5_bounds.2
    (by norm_num [w5Lo, l5Lo, s5Lo]) (by norm_num [l5Hi]) (by decide +kernel)
  constructor
  · simpa only [pLower, pLo, Rat.cast_add, primeDiag, Nat.cast_one, Int.cast_natCast,
      mul_add, mul_assoc] using add_le_add (add_le_add (add_le_add h2.1 h3.1) h4.1) h5.1
  · simpa only [pUpper, pHi, Rat.cast_add, primeDiag, Nat.cast_one, Int.cast_natCast,
      mul_add, mul_assoc] using add_le_add (add_le_add (add_le_add h2.2 h3.2) h4.2) h5.2

private def sLoInt (q : ℚ) := sumRec (fun k => ⌊2 * cw k / (cw k ^ 2 + q) * 2 ^ 64⌋) 1200
private def sHiInt (q : ℚ) := sumRec (fun k => ⌈2 * cw k / (cw k ^ 2 + q) * 2 ^ 64⌉) 1200

private def dLoInt (l h : ℚ) := sumRec (fun k =>
    ⌊min ((1 - (ehiN k : ℚ) / 2 ^ 64) * fLo k l h) ((1 - (eloN k : ℚ) / 2 ^ 64) * fLo k l h) * 2 ^ 64⌋) 1200
private def dHiInt (l h : ℚ) := sumRec (fun k =>
    ⌈max ((1 - (ehiN k : ℚ) / 2 ^ 64) * fHi k l h) ((1 - (eloN k : ℚ) / 2 ^ 64) * fHi k l h) * 2 ^ 64⌉) 1200

private theorem sLo_eq (q : ℚ) : SLo q = (sLoInt q : ℚ) / 2 ^ 64 := by
  rw [sLoInt, sumRec_div]
  rfl
private theorem sHi_eq (q : ℚ) : SHi q = (sHiInt q : ℚ) / 2 ^ 64 := by
  rw [sHiInt, sumRec_div]
  rfl
private theorem dLo_eq (l h : ℚ) : DhLo l h = (dLoInt l h : ℚ) / 2 ^ 64 := by
  rw [dLoInt, sumRec_div, DhLo]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl, hh⟩ := integer_table_values (mem_range.mp hk)
  rw [← hl, ← hh]
  rfl
private theorem dHi_eq (l h : ℚ) : DhHi l h = (dHiInt l h : ℚ) / 2 ^ 64 := by
  rw [dHiInt, sumRec_div, DhHi]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hl, hh⟩ := integer_table_values (mem_range.mp hk)
  rw [← hl, ← hh]
  rfl

private def loOne : ℚ := 62751943323787 / 2 ^ 48
private def hiOne : ℚ := 62751943323805 / 2 ^ 48

private theorem sLo_checked : sLoInt qHi = 118676856080901207126 := by decide +kernel
private theorem sHi_checked : sHiInt qLo = 118676856080901208326 := by decide +kernel
private theorem dLo_checked : dLoInt qLo qHi = 195885624981687052 := by decide +kernel
private theorem dHi_checked : dHiInt qLo qHi = 195885624981688254 := by decide +kernel

private theorem endpoints_ok :
    loOne ≤ (13 / 8) * hpLo qLo qHi + 2 * DLo qLo qHi - pUpper ∧
    (13 / 8) * hpHi qLo qHi + 2 * DHi qLo qHi - pLower ≤ hiOne := by
  simp only [hpLo, hpHi, DLo, DHi, sLo_eq, sHi_eq, dLo_eq, dHi_eq,
    sLo_checked, sHi_checked, dLo_checked, dHi_checked]
  constructor <;> decide +kernel

/-- The first nonzero frequency lies in the exact v2 archive interval. -/
theorem diag_mem_one {M : ℕ} (hM : 5 ≤ M) :
    (((62751943323787 : ℚ) / 2 ^ 48 : ℚ) : ℝ) ≤ cvsEntry M (13 / 8) 1 1 ∧
      cvsEntry M (13 / 8) 1 1 ≤ (((62751943323805 : ℚ) / 2 ^ 48 : ℚ) : ℝ) := by
  change (loOne : ℝ) ≤ cvsEntry M (13 / 8) 1 1 ∧ cvsEntry M (13 / 8) 1 1 ≤ hiOne
  have hp0 : (0 : ℝ) ≤ (piLo : ℝ) := by norm_num [piLo]
  have hq : (qLo : ℝ) ≤ (omegaAt 1)^2 ∧ (omegaAt 1)^2 ≤ qHi := by
    simp only [qLo, qHi, omegaAt]
    push_cast
    norm_num only [Int.cast_one, mul_one]
    constructor
    · apply pow_le_pow_left₀ (by positivity)
      linarith [pi_bounds.1]
    · apply pow_le_pow_left₀ (by positivity)
      linarith [pi_bounds.2]
  have h0 : (0 : ℚ) ≤ qLo := by unfold qLo; positivity
  have H := hplus_bounds h0 hq.1 hq.2 (by decide +kernel) (by decide +kernel)
  have D := D_bounds h0 hq.1 hq.2
  have P := p_bounds
  rw [cvsEntry_diag_eq hM]
  have eL := (Rat.cast_le (K := ℝ)).mpr endpoints_ok.1
  have eU := (Rat.cast_le (K := ℝ)).mpr endpoints_ok.2
  push_cast at eL eU
  constructor <;> linarith only [H.1, H.2, D.1, D.2, P.1, P.2, eL, eU]

end AEGIS.CvSDiagL138V1

#print axioms AEGIS.CvSDiagL138V1.diag_mem_one
