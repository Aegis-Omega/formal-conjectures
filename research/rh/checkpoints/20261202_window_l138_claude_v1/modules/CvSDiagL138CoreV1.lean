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
import CvSDiagL138ZeroCoreV1

/-!
# The diagonal entries `cvsEntry M (13/8) n n` for every `n`

For every prime cutoff `M ≥ 5`, with `ω = 2πn/L`, `L = 13/8`,

  `cvsEntry M L n n = L h₊(ω) + 2 D(ω) − L Σ_{q=2,3,4,5} ppw_q (1 − log q/L) cos(ω log q)`

(`cvsEntry_diag_eq`, the `n`-version of `CvSDiagL138ZeroCoreV1.cvsEntry_diag_zero_eq`). `h₊` uses
`CvSHplusK1200V1` and `D` the telescoped series `CvSDiagL138ZeroCoreV1.D_bounds` (`K = 1200`), both for
`r² ∈ [ql n, qh n]`; `cos(ω x) = sin(π(16 n x/13 + 1/2))` is enclosed by `sinPi_bounds`.
`diagCheck_sound` turns a passing Boolean check into a box. Port of `CvSDiagL85V1` (prime power `5` added).
Not RH.
-/

open Finset

namespace AEGIS.CvSDiagL138CoreV1

open AEGIS.CvSArchSourceV1 AEGIS.CvSDigammaSeriesV1 AEGIS.CvSDiagTelV1
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds)
open AEGIS.CvSTauPrimeL12V1 (l2Lo l2Hi l3Lo l3Hi log2_bounds log3_bounds s2Lo s3Lo thLo sinPiLo
  sinPiHi sinPi_bounds mul_lo mul_hi piLo_nonneg w2Lo w2Hi w3Lo w3Hi w2_bounds w3_bounds)
open AEGIS.CvSPrimeFiveV1 (l5Lo l5Hi s5Lo w5Lo w5Hi log5_bounds w5_bounds)
open AEGIS.CvSNodeL138V1 (node_one node_two node_three node_four node_big)
open AEGIS.CvSTraceM4SlackV1 (ppw_three)
open AEGIS.CvSHplusBoundsV1 (ppw_zero)
open AEGIS.CvSHplusK1200V1 (logOk aK hpLo hpHi hplus_bounds)
open AEGIS.CvSDiagL138ZeroSampleV1 (DLo DHi Dser D_bounds product_box)
open AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSQuadV1 AEGIS.CvSArchDiagV1 AEGIS.CvSRowTailV1
open AEGIS.RHKreinZetaBridgeV3

/-- **The diagonal entry at `L = 13/8`.** -/
theorem cvsEntry_diag_eq {M : ℕ} (hM : 5 ≤ M) (n : ℤ) :
    cvsEntry M (13 / 8) n n = 13 / 8 * hplus (2 * Real.pi * n / (13 / 8)) +
      2 * Dser (2 * Real.pi * n / (13 / 8)) -
      (13 / 8 * (ppw 1 * (1 - Real.log 2 / (13 / 8))) *
          Real.cos (2 * Real.pi * n / (13 / 8) * Real.log 2) +
        13 / 8 * (ppw 2 * (1 - Real.log 3 / (13 / 8))) *
          Real.cos (2 * Real.pi * n / (13 / 8) * Real.log 3) +
        13 / 8 * (ppw 3 * (1 - 2 * Real.log 2 / (13 / 8))) *
          Real.cos (2 * Real.pi * n / (13 / 8) * (2 * Real.log 2)) +
        13 / 8 * (ppw 4 * (1 - Real.log 5 / (13 / 8))) *
          Real.cos (2 * Real.pi * n / (13 / 8) * Real.log 5)) := by
  have hL : (0 : ℝ) < 13 / 8 := by norm_num
  rw [cvsEntry, hplus_cosB_diag hL n]
  simp only [blockFn_diag hL n]
  have hz : ∀ j ∈ range M, j ∉ range 5 → ppw j * (Real.pi * (13 / 8 * diagProfile (13 / 8) n
      (min |Real.log ((j + 1 : ℕ) : ℝ)| (13 / 8)))) = 0 := by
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
  simp only [diagProfile, Dser]
  field_simp
  ring

/-! ### The prime part -/

def c2Lo : ℚ := 13 / 8 * w2Lo * (1 - l2Hi / (13 / 8))
def c2Hi : ℚ := 13 / 8 * w2Hi * (1 - l2Lo / (13 / 8))
def c3Lo : ℚ := 13 / 8 * w3Lo * (1 - l3Hi / (13 / 8))
def c3Hi : ℚ := 13 / 8 * w3Hi * (1 - l3Lo / (13 / 8))
def c4Lo : ℚ := 13 / 8 * l2Lo * (1 - 2 * l2Hi / (13 / 8))
def c4Hi : ℚ := 13 / 8 * l2Hi * (1 - 2 * l2Lo / (13 / 8))
def c5Lo : ℚ := 13 / 8 * w5Lo * (1 - l5Hi / (13 / 8))
def c5Hi : ℚ := 13 / 8 * w5Hi * (1 - l5Lo / (13 / 8))

theorem coef_bounds :
    ((c2Lo : ℝ) ≤ 13 / 8 * (ppw 1 * (1 - Real.log 2 / (13 / 8))) ∧
      13 / 8 * (ppw 1 * (1 - Real.log 2 / (13 / 8))) ≤ c2Hi ∧ (0 : ℝ) ≤ c2Lo) ∧
    ((c3Lo : ℝ) ≤ 13 / 8 * (ppw 2 * (1 - Real.log 3 / (13 / 8))) ∧
      13 / 8 * (ppw 2 * (1 - Real.log 3 / (13 / 8))) ≤ c3Hi ∧ (0 : ℝ) ≤ c3Lo) ∧
    ((c4Lo : ℝ) ≤ 13 / 8 * (ppw 3 * (1 - 2 * Real.log 2 / (13 / 8))) ∧
      13 / 8 * (ppw 3 * (1 - 2 * Real.log 2 / (13 / 8))) ≤ c4Hi ∧ (0 : ℝ) ≤ c4Lo) ∧
    ((c5Lo : ℝ) ≤ 13 / 8 * (ppw 4 * (1 - Real.log 5 / (13 / 8))) ∧
      13 / 8 * (ppw 4 * (1 - Real.log 5 / (13 / 8))) ≤ c5Hi ∧ (0 : ℝ) ≤ c5Lo) := by
  have hw4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact log2_bounds
  have hx4l : ((2 * l2Lo : ℚ) : ℝ) ≤ 2 * Real.log 2 := by push_cast; linarith [log2_bounds.1]
  have hx4h : 2 * Real.log 2 ≤ ((2 * l2Hi : ℚ) : ℝ) := by push_cast; linarith [log2_bounds.2]
  have p2 := product_box w2_bounds.1 w2_bounds.2 log2_bounds.1 log2_bounds.2
    (by norm_num [w2Lo, l2Lo, s2Lo]) (by norm_num [l2Hi])
  have p3 := product_box w3_bounds.1 w3_bounds.2 log3_bounds.1 log3_bounds.2
    (by norm_num [w3Lo, l3Lo, s3Lo]) (by norm_num [l3Hi])
  have p4 := product_box hw4.1 hw4.2 hx4l hx4h (by norm_num [l2Lo]) (by norm_num [l2Hi])
  have p5 := product_box w5_bounds.1 w5_bounds.2 log5_bounds.1 log5_bounds.2
    (by norm_num [w5Lo, l5Lo, s5Lo]) (by norm_num [l5Hi])
  have z2 : (0 : ℝ) ≤ c2Lo := by norm_num [c2Lo, w2Lo, l2Lo, l2Hi, s2Lo]
  have z3 : (0 : ℝ) ≤ c3Lo := by norm_num [c3Lo, w3Lo, l3Lo, l3Hi, s3Lo]
  have z4 : (0 : ℝ) ≤ c4Lo := by norm_num [c4Lo, l2Lo, l2Hi]
  have z5 : (0 : ℝ) ≤ c5Lo := by norm_num [c5Lo, w5Lo, l5Lo, l5Hi, s5Lo]
  simp only [c2Lo, c2Hi, c3Lo, c3Hi, c4Lo, c4Hi, c5Lo, c5Hi] at z2 z3 z4 z5 ⊢
  push_cast at p2 p3 p4 p5 z2 z3 z4 z5 ⊢
  exact ⟨⟨p2.1, p2.2, z2⟩, ⟨p3.1, p3.2, z3⟩, ⟨p4.1, p4.2, z4⟩, ⟨p5.1, p5.2, z5⟩⟩

theorem cos_eq_sin (n : ℕ) (x : ℝ) :
    Real.cos (2 * Real.pi * (n : ℤ) / (13 / 8) * x) =
      Real.sin (Real.pi * (16 * n * x / 13 + 1 / 2)) := by
  rw [← Real.sin_add_pi_div_two]
  congr 1
  push_cast
  ring

/-- The argument interval of `cos(ω x)` for a rational enclosure `[xl, xh] ∋ x`, `x ≥ 0`. -/
def uL (n : ℕ) (xl : ℚ) : ℚ := 16 * n * xl / 13 + 1 / 2
def uH (n : ℕ) (xh : ℚ) : ℚ := 16 * n * xh / 13 + 1 / 2

theorem cos_bounds (n : ℕ) {x : ℝ} {xl xh : ℚ} (hl : (xl : ℝ) ≤ x) (hh : x ≤ xh)
    (hok : |thLo (uL n xl)| ≤ 2) :
    (sinPiLo (uL n xl) (uH n xh) : ℝ) ≤ Real.cos (2 * Real.pi * (n : ℤ) / (13 / 8) * x) ∧
      Real.cos (2 * Real.pi * (n : ℤ) / (13 / 8) * x) ≤ sinPiHi (uL n xl) (uH n xh) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [cos_eq_sin]
  exact sinPi_bounds (by simp only [uL]; push_cast; gcongr)
    (by simp only [uH]; push_cast; gcongr) hok

def termLo (n : ℕ) (cl ch xl xh : ℚ) : ℚ :=
  min (cl * sinPiLo (uL n xl) (uH n xh)) (ch * sinPiLo (uL n xl) (uH n xh))
def termHi (n : ℕ) (cl ch xl xh : ℚ) : ℚ :=
  max (cl * sinPiHi (uL n xl) (uH n xh)) (ch * sinPiHi (uL n xl) (uH n xh))

theorem term_bounds (n : ℕ) {w x : ℝ} {cl ch xl xh : ℚ} (hc0 : (0 : ℝ) ≤ cl) (hcl : (cl : ℝ) ≤ w)
    (hch : w ≤ ch) (hl : (xl : ℝ) ≤ x) (hh : x ≤ xh) (hok : |thLo (uL n xl)| ≤ 2) :
    (termLo n cl ch xl xh : ℝ) ≤ w * Real.cos (2 * Real.pi * (n : ℤ) / (13 / 8) * x) ∧
      w * Real.cos (2 * Real.pi * (n : ℤ) / (13 / 8) * x) ≤ termHi n cl ch xl xh := by
  have s := cos_bounds n hl hh hok
  simp only [termLo, termHi]
  push_cast
  exact ⟨mul_lo hc0 hcl hch s.1, mul_hi hc0 hcl hch s.2⟩

def PLo (n : ℕ) : ℚ := termLo n c2Lo c2Hi l2Lo l2Hi + termLo n c3Lo c3Hi l3Lo l3Hi +
  termLo n c4Lo c4Hi (2 * l2Lo) (2 * l2Hi) + termLo n c5Lo c5Hi l5Lo l5Hi
def PHi (n : ℕ) : ℚ := termHi n c2Lo c2Hi l2Lo l2Hi + termHi n c3Lo c3Hi l3Lo l3Hi +
  termHi n c4Lo c4Hi (2 * l2Lo) (2 * l2Hi) + termHi n c5Lo c5Hi l5Lo l5Hi

def primeOk (n : ℕ) : Bool :=
  decide (|thLo (uL n l2Lo)| ≤ 2) && decide (|thLo (uL n l3Lo)| ≤ 2) &&
    decide (|thLo (uL n (2 * l2Lo))| ≤ 2) && decide (|thLo (uL n l5Lo)| ≤ 2)

/-! ### The kernel check -/

def ql (n : ℕ) : ℚ := (16 * piLo * n / 13) ^ 2
def qh (n : ℕ) : ℚ := (16 * piHi * n / 13) ^ 2

theorem q_bounds (n : ℕ) : (ql n : ℝ) ≤ (2 * Real.pi * (n : ℤ) / (13 / 8)) ^ 2 ∧
    (2 * Real.pi * (n : ℤ) / (13 / 8)) ^ 2 ≤ qh n := by
  have hp := pi_bounds
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp0 : (0 : ℝ) ≤ piLo := piLo_nonneg
  have e : 2 * Real.pi * ((n : ℤ) : ℝ) / (13 / 8) = 16 * Real.pi * n / 13 := by push_cast; ring
  rw [e]
  simp only [ql, qh]
  push_cast
  constructor
  · exact pow_le_pow_left₀ (by positivity) (by gcongr; exact hp.1.le) 2
  · exact pow_le_pow_left₀ (by positivity) (by gcongr; exact hp.2.le) 2

def entryLo (n : ℕ) : ℚ := 13 / 8 * hpLo (ql n) (qh n) + 2 * DLo (ql n) (qh n) - PHi n
def entryHi (n : ℕ) : ℚ := 13 / 8 * hpHi (ql n) (qh n) + 2 * DHi (ql n) (qh n) - PLo n

def diagCheck (n : ℕ) (lo hi : ℚ) : Bool :=
  logOk (aK ^ 2 + ql n) && logOk (aK ^ 2 + qh n) && primeOk n &&
    decide (lo ≤ entryLo n) && decide (entryHi n ≤ hi)

theorem diagCheck_sound {M : ℕ} (hM : 5 ≤ M) {n : ℕ} {lo hi : ℚ} (h : diagCheck n lo hi = true) :
    (lo : ℝ) ≤ cvsEntry M (13 / 8) n n ∧ cvsEntry M (13 / 8) n n ≤ hi := by
  simp only [diagCheck, primeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl, hh⟩, ⟨⟨⟨o2, o3⟩, o4⟩, o5⟩⟩, hlo⟩, hhi⟩ := h
  have q := q_bounds n
  have hq0 : (0 : ℚ) ≤ ql n := by simp only [ql]; positivity
  have H := hplus_bounds hq0 q.1 q.2 hl hh
  have Dd := D_bounds hq0 q.1 q.2
  obtain ⟨⟨a2, b2, z2⟩, ⟨a3, b3, z3⟩, ⟨a4, b4, z4⟩, ⟨a5, b5, z5⟩⟩ := coef_bounds
  have l2 := log2_bounds
  have t2 := term_bounds n z2 a2 b2 l2.1 l2.2 o2
  have t3 := term_bounds n z3 a3 b3 log3_bounds.1 log3_bounds.2 o3
  have t4 := term_bounds n z4 a4 b4 (x := 2 * Real.log 2) (xl := 2 * l2Lo) (xh := 2 * l2Hi)
    (by push_cast; linarith [l2.1]) (by push_cast; linarith [l2.2]) o4
  have t5 := term_bounds n z5 a5 b5 log5_bounds.1 log5_bounds.2 o5
  have hlo' : (lo : ℝ) ≤ entryLo n := by exact_mod_cast hlo
  have hhi' : (entryHi n : ℝ) ≤ hi := by exact_mod_cast hhi
  simp only [entryLo, entryHi, PLo, PHi] at hlo' hhi'
  push_cast at hlo' hhi'
  rw [cvsEntry_diag_eq hM]
  constructor <;> linarith [H.1, H.2, Dd.1, Dd.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2]

end AEGIS.CvSDiagL138CoreV1

#print axioms AEGIS.CvSDiagL138CoreV1.cvsEntry_diag_eq
#print axioms AEGIS.CvSDiagL138CoreV1.diagCheck_sound
