/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import CvSDiagTelV1
import CvSTauL138ConstantsV1
import CvSNodeL138V1
import CvSHplusK1200V1
import CvSTraceM4SlackV1
import CvSLowBlockMatrixV1
import Mathlib.Data.List.GetD

/-! A single original L=13/8 diagonal input box, checked with exact telescoping constructors. -/
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace AEGIS.CvSDiagL138ZeroSampleV1

open AEGIS.CvSArchSourceV1 AEGIS.CvSDigammaSeriesV1 AEGIS.CvSDiagTelV1
open AEGIS.CvSTauL138ConstantsV1 (Elo Ehi E_bounds)
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds cw cw_cast rdn rup rdn_le le_rup)
open AEGIS.CvSTauPrimeL12V1 (l2Lo l2Hi l3Lo l3Hi log2_bounds log3_bounds s2Lo s3Lo
  mul_lo mul_hi w2Lo w2Hi w3Lo w3Hi w2_bounds w3_bounds)
open AEGIS.CvSPrimeFiveV1 (l5Lo l5Hi s5Lo w5Lo w5Hi log5_bounds w5_bounds)
open AEGIS.CvSHplusK1200V1 (logOk aK aK_cast idivLo idivHi idiv_bounds hpLo hpHi hplus_bounds
  fLo fHi gDLo gDHi)
open AEGIS.CvSNodeL138V1 (node_one node_two node_three node_four node_big)
open AEGIS.CvSTraceM4SlackV1 (ppw_three)
open AEGIS.CvSHplusBoundsV1 (ppw_zero)
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSQuadV1 AEGIS.CvSArchDiagV1 AEGIS.CvSRowTailV1
open AEGIS.RHKreinZetaBridgeV3

def EloL : List ℚ := [
  511605816403919681 / 1152921504606846976,
  317393764050614323 / 18446744073709551616,
  12306691771791057 / 18446744073709551616,
  477182224480369 / 18446744073709551616,
  18502362745605 / 18446744073709551616,
  179353614619 / 4611686018427387904,
  13908588657 / 9223372036854775808,
  539294507 / 9223372036854775808,
  20910717 / 9223372036854775808,
  202699 / 2305843009213693952,
  62875 / 18446744073709551616,
  2437 / 18446744073709551616
]
def EhiL : List ℚ := ([
  8185693062462714897 / 18446744073709551616,
  79348441012653581 / 4611686018427387904,
  6153345885895529 / 9223372036854775808,
  238591112240185 / 9223372036854775808,
  9251181372803 / 9223372036854775808,
  717414458477 / 18446744073709551616,
  27817177315 / 18446744073709551616,
  1078589015 / 18446744073709551616,
  41821435 / 18446744073709551616,
  1621593 / 18446744073709551616,
  15719 / 4611686018427387904,
  1219 / 9223372036854775808
] : List ℚ) ++ List.replicate 1188 (95 / 18446744073709551616 : ℚ)
def ehK : ℚ := 95 / 18446744073709551616

theorem E_head_check : ((List.range 12).all fun k => decide (EloL.getD k 0 ≤ Elo k) &&
    decide (Ehi k ≤ EhiL.getD k 1) && decide (EhiL.getD k 1 ≤ 1)) = true := by
  decide +kernel

theorem E_tail_check : Ehi 12 ≤ ehK ∧ ehK ≤ 1 := by
  decide +kernel

/-- Check the twelve distinct entries and prove the repeated tail uniformly. -/
theorem E_check : ((List.range 1200).all fun k => decide (EloL.getD k 0 ≤ Elo k) &&
    decide (Ehi k ≤ EhiL.getD k 1) && decide (EhiL.getD k 1 ≤ 1)) = true ∧ Ehi 1200 ≤ ehK := by
  constructor
  · simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro k hk
    by_cases h : k < 12
    · have H := E_head_check
      simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at H
      exact H k h
    · have hk12 : 12 ≤ k := by omega
      have hloL : EloL.getD k 0 = 0 :=
        List.getD_eq_default _ _ (by simpa only [EloL, List.length_cons, List.length_nil] using hk12)
      have hlo : Elo k = 0 := by
        simp only [AEGIS.CvSTauL138ConstantsV1.Elo, AEGIS.CvSTauL12V1.j0, h, if_false]
      have hhi : Ehi k = Ehi 12 := by
        simp only [AEGIS.CvSTauL138ConstantsV1.Ehi, AEGIS.CvSTauL12V1.j0,
          Nat.min_eq_right hk12, Nat.min_self]
      have hhiL : EhiL.getD k 1 = ehK := by
        rw [EhiL, List.getD_append_right _ _ _ _ (by simpa using hk12)]
        apply List.getD_replicate
        change k - 12 < 1188
        omega
      rw [hloL, hlo, hhi, hhiL]
      exact ⟨⟨le_refl 0, E_tail_check.1⟩, E_tail_check.2⟩
  · exact E_tail_check.1

#print axioms E_check

theorem EL_bounds {k : ℕ} (hk : k < 1200) :
    ((EloL.getD k 0 : ℚ) : ℝ) ≤ Real.exp (-archWidth k * (13 / 8)) ∧
      Real.exp (-archWidth k * (13 / 8)) ≤ ((EhiL.getD k 1 : ℚ) : ℝ) ∧
      ((EhiL.getD k 1 : ℚ) : ℝ) ≤ 1 := by
  have h := E_check.1
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h k hk
  have e := E_bounds k
  refine ⟨le_trans (by exact_mod_cast h1) e.1, le_trans e.2.1 (by exact_mod_cast h2),
    by exact_mod_cast h3⟩

def DhLo (ql qh : ℚ) : ℚ := ∑ k ∈ range 1200,
  rdn (min ((1 - EhiL.getD k 1) * fLo k ql qh) ((1 - EloL.getD k 0) * fLo k ql qh))
def DhHi (ql qh : ℚ) : ℚ := ∑ k ∈ range 1200,
  rup (max ((1 - EhiL.getD k 1) * fHi k ql qh) ((1 - EloL.getD k 0) * fHi k ql qh))

def hDHi : ℚ := 1 / (4 * aK ^ 5) + ehK / (2 * aK)

def DLo (ql qh : ℚ) : ℚ := DhLo ql qh + gDLo ql qh - hDHi
def DHi (ql qh : ℚ) : ℚ := DhHi ql qh + gDHi ql qh + hDHi

/-- The archimedean diagonal series `D(r) = Σ_k (1 − e^{−c_k L})(c_k² − r²)/(c_k² + r²)²`. -/
noncomputable def Dser (r : ℝ) : ℝ :=
  ∑' k, (1 - Real.exp (-archWidth k * (13 / 8))) * (archWidth k ^ 2 - r ^ 2) /
    (archWidth k ^ 2 + r ^ 2) ^ 2

theorem D_bounds {r : ℝ} {ql qh : ℚ} (h0 : 0 ≤ ql) (h1 : (ql : ℝ) ≤ r ^ 2) (h2 : r ^ 2 ≤ qh) :
    (DLo ql qh : ℝ) ≤ Dser r ∧ Dser r ≤ DHi ql qh := by
  have T := abs_le.mp (diagSeries_tel r (L := 13 / 8) (by norm_num) (K := 1200) (by norm_num))
  simp only [gD, hD] at T
  rw [← aK_cast] at T
  have h0' : (0 : ℝ) ≤ ql := by exact_mod_cast h0
  have ha : (0 : ℝ) < aK := by norm_num [aK]
  -- the head
  have hcast : ∀ k : ℕ, ((cw k : ℚ) : ℝ) = archWidth k := cw_cast
  have H : (DhLo ql qh : ℝ) ≤ ∑ k ∈ range 1200, (1 - Real.exp (-archWidth k * (13 / 8))) *
        (archWidth k ^ 2 - r ^ 2) / (archWidth k ^ 2 + r ^ 2) ^ 2 ∧
      ∑ k ∈ range 1200, (1 - Real.exp (-archWidth k * (13 / 8))) *
        (archWidth k ^ 2 - r ^ 2) / (archWidth k ^ 2 + r ^ 2) ^ 2 ≤ ((DhHi ql qh : ℚ) : ℝ) := by
    simp only [DhLo, DhHi]
    push_cast
    have hterm : ∀ k ∈ range 1200, ((min ((1 - EhiL.getD k 1) * fLo k ql qh)
          ((1 - EloL.getD k 0) * fLo k ql qh) : ℚ) : ℝ) ≤
          (1 - Real.exp (-archWidth k * (13 / 8))) * (archWidth k ^ 2 - r ^ 2) /
            (archWidth k ^ 2 + r ^ 2) ^ 2 ∧
        (1 - Real.exp (-archWidth k * (13 / 8))) * (archWidth k ^ 2 - r ^ 2) /
            (archWidth k ^ 2 + r ^ 2) ^ 2 ≤
          ((max ((1 - EhiL.getD k 1) * fHi k ql qh) ((1 - EloL.getD k 0) * fHi k ql qh) : ℚ) : ℝ) := by
      intro k hk
      have hk1200 : k < 1200 := mem_range.mp hk
      have E := EL_bounds hk1200
      have hc := archWidth_pos k
      have F := idiv_bounds (n := archWidth k ^ 2 - r ^ 2) (d := (archWidth k ^ 2 + r ^ 2) ^ 2)
        (nl := cw k ^ 2 - qh) (nh := cw k ^ 2 - ql) (dl := (cw k ^ 2 + ql) ^ 2)
        (dh := (cw k ^ 2 + qh) ^ 2)
        (by push_cast [hcast]; linarith) (by push_cast [hcast]; linarith)
        (by push_cast [hcast]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by push_cast [hcast]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (by have : (0 : ℚ) < cw k := by simp [cw]; positivity
            positivity)
      have e1 : (0 : ℝ) ≤ 1 - ((EhiL.getD k 1 : ℚ) : ℝ) := by linarith [E.2.2]
      rw [mul_div_assoc]
      push_cast
      constructor
      · exact mul_lo e1 (by linarith [E.2.1]) (by linarith [E.1]) (by simpa [fLo] using F.1)
      · exact mul_hi e1 (by linarith [E.2.1]) (by linarith [E.1]) (by simpa [fHi] using F.2)
    constructor
    · refine sum_le_sum fun k hk => ?_
      have u := (hterm k hk).1
      exact (rdn_le _).trans u
    · refine sum_le_sum fun k hk => ?_
      have u := (hterm k hk).2
      exact u.trans (le_rup _)
  -- the telescoped tail profile gD
  have G1 : (aK : ℝ) / ((aK : ℝ) ^ 2 + qh) / 2 ≤ (aK : ℝ) / ((aK : ℝ) ^ 2 + r ^ 2) / 2 := by
    gcongr
  have G2 : (aK : ℝ) / ((aK : ℝ) ^ 2 + r ^ 2) / 2 ≤ (aK : ℝ) / ((aK : ℝ) ^ 2 + ql) / 2 := by
    gcongr
  have C := idiv_bounds (n := (aK : ℝ) ^ 3 - 3 * aK * r ^ 2) (d := ((aK : ℝ) ^ 2 + r ^ 2) ^ 3)
    (nl := aK ^ 3 - 3 * aK * qh) (nh := aK ^ 3 - 3 * aK * ql) (dl := (aK ^ 2 + ql) ^ 3)
    (dh := (aK ^ 2 + qh) ^ 3)
    (by push_cast; nlinarith) (by push_cast; nlinarith)
    (by push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 3)
    (by push_cast; exact pow_le_pow_left₀ (by positivity) (by linarith) 3)
    (pow_pos (by have : (0 : ℚ) < aK ^ 2 := by norm_num [aK]
                 linarith) 3)
  -- the tail budget
  have hE : Real.exp (-archWidth 1200 * (13 / 8)) ≤ ehK := by
    have e := (E_bounds 1200).2.1
    exact e.trans (by exact_mod_cast E_check.2)
  have hT : 1 / (4 * (aK : ℝ) ^ 5) + Real.exp (-archWidth 1200 * (13 / 8)) / (2 * aK) ≤ hDHi := by
    simp only [hDHi]; push_cast
    have : Real.exp (-archWidth 1200 * (13 / 8)) / (2 * aK) ≤ (ehK : ℝ) / (2 * aK) := by gcongr
    linarith
  simp only [DLo, DHi, gDLo, gDHi, Dser]
  push_cast
  constructor <;> linarith [T.1, T.2, H.1, H.2, C.1, C.2]

#print axioms D_bounds

noncomputable def primeZero : ℝ := (13 / 8) *
  (ppw 1 * (1 - Real.log 2 / (13 / 8)) +
   ppw 2 * (1 - Real.log 3 / (13 / 8)) +
   ppw 3 * (1 - 2 * Real.log 2 / (13 / 8)) +
   ppw 4 * (1 - Real.log 5 / (13 / 8)))

def prime0Lo : ℚ := (13 / 8) * w2Lo * (1 - l2Hi / (13 / 8)) +
  (13 / 8) * w3Lo * (1 - l3Hi / (13 / 8)) +
  (13 / 8) * l2Lo * (1 - 2 * l2Hi / (13 / 8)) +
  (13 / 8) * w5Lo * (1 - l5Hi / (13 / 8))
def prime0Hi : ℚ := (13 / 8) * w2Hi * (1 - l2Lo / (13 / 8)) +
  (13 / 8) * w3Hi * (1 - l3Lo / (13 / 8)) +
  (13 / 8) * l2Hi * (1 - 2 * l2Lo / (13 / 8)) +
  (13 / 8) * w5Hi * (1 - l5Lo / (13 / 8))

theorem product_box {w x : ℝ} {wl wh xl xh : ℚ}
    (hwL : (wl : ℝ) ≤ w) (hwH : w ≤ wh) (hxL : (xl : ℝ) ≤ x) (hxH : x ≤ xh)
    (hw0 : 0 ≤ wl) (hc0 : 0 ≤ 1 - xh / (13 / 8)) :
    (((13 / 8 * wl * (1 - xh / (13 / 8)) : ℚ) : ℝ) ≤ (13 / 8) * (w * (1 - x / (13 / 8))) ∧
      (13 / 8) * (w * (1 - x / (13 / 8))) ≤ ((13 / 8 * wh * (1 - xl / (13 / 8)) : ℚ) : ℝ)) := by
  have hwl : (0 : ℝ) ≤ wl := by exact_mod_cast hw0
  have hc : (0 : ℝ) ≤ 1 - (xh : ℝ) / (13 / 8) := by
    have h : (0 : ℝ) ≤ ((1 - xh / (13 / 8) : ℚ) : ℝ) := Rat.cast_nonneg.mpr hc0
    push_cast at h
    exact h
  have cl : 1 - (xh : ℝ) / (13 / 8) ≤ 1 - x / (13 / 8) := by linarith
  have ch : 1 - x / (13 / 8) ≤ 1 - (xl : ℝ) / (13 / 8) := by linarith
  have a := mul_le_mul hwL cl hc (hwl.trans hwL)
  have b := mul_le_mul hwH ch (hc.trans cl) ((hwl.trans hwL).trans hwH)
  push_cast
  constructor
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left a (show (0 : ℝ) ≤ 13 / 8 by norm_num)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left b (show (0 : ℝ) ≤ 13 / 8 by norm_num)

theorem prime0_bounds : (prime0Lo : ℝ) ≤ primeZero ∧ primeZero ≤ prime0Hi := by
  have hw4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact log2_bounds
  have hx4l : ((2 * l2Lo : ℚ) : ℝ) ≤ 2 * Real.log 2 := by push_cast; linarith [log2_bounds.1]
  have hx4h : 2 * Real.log 2 ≤ ((2 * l2Hi : ℚ) : ℝ) := by push_cast; linarith [log2_bounds.2]
  have p2 := product_box w2_bounds.1 w2_bounds.2 log2_bounds.1 log2_bounds.2
    (by norm_num [w2Lo, l2Lo, s2Lo]) (by norm_num [l2Hi])
  have p3 := product_box w3_bounds.1 w3_bounds.2 log3_bounds.1 log3_bounds.2
    (by norm_num [w3Lo, l3Lo, s3Lo]) (by norm_num [l3Hi])
  have p4 := product_box hw4.1 hw4.2 hx4l hx4h
    (by norm_num [l2Lo]) (by norm_num [l2Hi])
  have p5 := product_box w5_bounds.1 w5_bounds.2 log5_bounds.1 log5_bounds.2
    (by norm_num [w5Lo, l5Lo, s5Lo]) (by norm_num [l5Hi])
  simp only [prime0Lo, prime0Hi, primeZero]
  push_cast at p2 p3 p4 p5 ⊢
  constructor <;> nlinarith [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2]

#print axioms prime0_bounds

theorem cvsEntry_diag_zero_eq {M : ℕ} (hM : 5 ≤ M) :
    cvsEntry M (13 / 8) 0 0 = (13 / 8) * hplus 0 + 2 * Dser 0 - primeZero := by
  have hL : (0 : ℝ) < 13 / 8 := by norm_num
  rw [cvsEntry, hplus_cosB_diag hL 0]
  simp only [blockFn_diag hL 0]
  have hz : ∀ j ∈ range M, j ∉ range 5 → ppw j *
      (Real.pi * ((13 / 8) * diagProfile (13 / 8) 0 (min |Real.log ((j + 1 : ℕ) : ℝ)| (13 / 8)))) = 0 := by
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
  simp only [diagProfile, Dser, primeZero]
  norm_num only [Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one]
  field_simp
  ring

#print axioms cvsEntry_diag_zero_eq

def entryLo : ℚ := (13 / 8) * hpLo 0 0 + 2 * DLo 0 0 - prime0Hi
def entryHi : ℚ := (13 / 8) * hpHi 0 0 + 2 * DHi 0 0 - prime0Lo

def lo : ℚ := -1535659972387395 / 281474976710656
def hi : ℚ := -1535659972387377 / 281474976710656

end AEGIS.CvSDiagL138ZeroSampleV1
