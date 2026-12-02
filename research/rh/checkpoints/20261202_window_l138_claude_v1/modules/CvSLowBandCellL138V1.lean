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
import CvSLowBandDerivL138V1

/-!
# One low-band slack cell at 13/8

For a cell `a ≤ |t| ≤ b` (`0 ≤ a`), centre `c = (a+b)/2`, radius `r = (b−a)/2` and rational slack `s ≥ 0`,
`lowOk a b s` checks in exact rational arithmetic

  `11/10 − hpLo(a², a²) − QLo c + QdAbs c · r + Mhi a b · r²/2 ≤ s`,

where `QLo c ≤ Q c`, `|Q′ c| ≤ QdAbs c` (point enclosures of `sin`, `cos` by `sinPi_bounds`) and `|Q″| ≤ Mhi a b`
on `[a, b]`. `low_sound` then gives `0 ≤ Wt t (ScertM 5 t − 11/10) + B t + Wt t · s` with the boundary sum `B` of
`hcert` itself (`B_eq`). Not RH.
-/

open Finset

namespace AEGIS.CvSLowBandCellL138V1

open AEGIS.CvSNoSlackCoreL138V1 AEGIS.CvSLowBandDerivL138V1
open AEGIS.CvSDigammaSeriesV1 AEGIS.CvSTauL12V1 AEGIS.CvSTauPrimeL12V1 AEGIS.CvSDiagL12V1
  AEGIS.CvSHplusBoundsV1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSPrimeFiveV1 (l5Lo l5Hi log5_bounds log4_eq w5Lo w5Hi w5_bounds s5Lo)
open AEGIS.CvSTraceM4SlackV1 (ppw_three)

/-! ### Interval helpers -/

def kLo (k lo hi : ℚ) : ℚ := min (k * lo) (k * hi)
def kHi (k lo hi : ℚ) : ℚ := max (k * lo) (k * hi)

theorem k_mem {k lo hi : ℚ} {y : ℝ} (h1 : (lo : ℝ) ≤ y) (h2 : y ≤ hi) :
    (kLo k lo hi : ℝ) ≤ k * y ∧ k * y ≤ kHi k lo hi := by
  unfold kLo kHi
  push_cast
  rcases le_total 0 (k : ℝ) with hk | hk
  · constructor
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hk)
    · exact (mul_le_mul_of_nonneg_left h2 hk).trans (le_max_right _ _)
  · constructor
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hk)
    · exact (mul_le_mul_of_nonpos_left h1 hk).trans (le_max_left _ _)

def pLo (x1 x2 y1 y2 : ℚ) : ℚ := min (min (x1 * y1) (x1 * y2)) (min (x2 * y1) (x2 * y2))
def pHi (x1 x2 y1 y2 : ℚ) : ℚ := max (max (x1 * y1) (x1 * y2)) (max (x2 * y1) (x2 * y2))

theorem p_mem {x y : ℝ} {x1 x2 y1 y2 : ℚ} (hx1 : (x1 : ℝ) ≤ x) (hx2 : x ≤ x2) (hy1 : (y1 : ℝ) ≤ y)
    (hy2 : y ≤ y2) : (pLo x1 x2 y1 y2 : ℝ) ≤ x * y ∧ x * y ≤ pHi x1 x2 y1 y2 := by
  unfold pLo pHi
  push_cast
  constructor
  · rcases le_total 0 y with hy | hy
    · have : (x1 : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right hx1 hy
      rcases le_total 0 (x1 : ℝ) with h0 | h0
      · have : (x1 : ℝ) * y1 ≤ x1 * y := mul_le_mul_of_nonneg_left hy1 h0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
      · have : (x1 : ℝ) * y2 ≤ x1 * y := mul_le_mul_of_nonpos_left hy2 h0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
    · have : (x2 : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right hx2 hy
      rcases le_total 0 (x2 : ℝ) with h0 | h0
      · have : (x2 : ℝ) * y1 ≤ x2 * y := mul_le_mul_of_nonneg_left hy1 h0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
      · have : (x2 : ℝ) * y2 ≤ x2 * y := mul_le_mul_of_nonpos_left hy2 h0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  · rcases le_total 0 y with hy | hy
    · have : x * y ≤ x2 * y := mul_le_mul_of_nonneg_right hx2 hy
      rcases le_total 0 (x2 : ℝ) with h0 | h0
      · have : (x2 : ℝ) * y ≤ x2 * y2 := mul_le_mul_of_nonneg_left hy2 h0
        exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      · have : (x2 : ℝ) * y ≤ x2 * y1 := mul_le_mul_of_nonpos_left hy1 h0
        exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    · have : x * y ≤ x1 * y := mul_le_mul_of_nonpos_right hx1 hy
      rcases le_total 0 (x1 : ℝ) with h0 | h0
      · have : (x1 : ℝ) * y ≤ x1 * y2 := mul_le_mul_of_nonneg_left hy2 h0
        exact le_trans (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
      · have : (x1 : ℝ) * y ≤ x1 * y1 := mul_le_mul_of_nonpos_left hy1 h0
        exact le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))

/-! ### Point enclosures of `sin(x l)` and `cos(x l)` -/

def ulo (x lLo : ℚ) : ℚ := x * lLo / piHi
def uhi (x lHi : ℚ) : ℚ := x * lHi / piLo

def sinLo (x lLo lHi : ℚ) : ℚ := sinPiLo (ulo x lLo) (uhi x lHi)
def sinHi (x lLo lHi : ℚ) : ℚ := sinPiHi (ulo x lLo) (uhi x lHi)
def cosLo (x lLo lHi : ℚ) : ℚ := sinPiLo (ulo x lLo + 1 / 2) (uhi x lHi + 1 / 2)
def cosHi (x lLo lHi : ℚ) : ℚ := sinPiHi (ulo x lLo + 1 / 2) (uhi x lHi + 1 / 2)

def scOk (x lLo : ℚ) : Bool :=
  decide (|thLo (ulo x lLo)| ≤ 2) && decide (|thLo (ulo x lLo + 1 / 2)| ≤ 2)

theorem u_mem {x lLo lHi : ℚ} {l : ℝ} (hx : 0 ≤ x) (hl0 : 0 < (lLo : ℝ)) (hl : (lLo : ℝ) ≤ l)
    (hh : l ≤ lHi) : (ulo x lLo : ℝ) ≤ x * l / Real.pi ∧ x * l / Real.pi ≤ uhi x lHi := by
  have hπ := pi_bounds
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hpl : (0 : ℝ) < piLo := by norm_num [piLo]
  unfold ulo uhi
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by linarith) Real.pi_pos]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl hx') hπ.2.le Real.pi_pos.le
      (mul_nonneg hx' (by linarith))
  · rw [div_le_div_iff₀ Real.pi_pos hpl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hh hx') hπ.1.le hpl.le (mul_nonneg hx' (by linarith))

theorem sc_mem {x lLo lHi : ℚ} {l : ℝ} (hx : 0 ≤ x) (hl0 : 0 < (lLo : ℝ)) (hl : (lLo : ℝ) ≤ l)
    (hh : l ≤ lHi) (hok : scOk x lLo = true) :
    ((sinLo x lLo lHi : ℝ) ≤ Real.sin (x * l) ∧ Real.sin (x * l) ≤ sinHi x lLo lHi) ∧
    ((cosLo x lLo lHi : ℝ) ≤ Real.cos (x * l) ∧ Real.cos (x * l) ≤ cosHi x lLo lHi) := by
  simp only [scOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨u1, u2⟩ := u_mem hx hl0 hl hh
  have es : Real.sin (x * l) = Real.sin (Real.pi * (x * l / Real.pi)) := by
    congr 1; field_simp
  have ec : Real.cos (x * l) = Real.sin (Real.pi * (x * l / Real.pi + 1 / 2)) := by
    rw [← Real.cos_sub_pi_div_two]; congr 1; field_simp; ring
  refine ⟨?_, ?_⟩
  · rw [es]; exact sinPi_bounds u1 u2 hok.1
  · rw [ec]
    exact sinPi_bounds (by push_cast; linarith) (by push_cast; linarith) hok.2

/-! ### Rational values of the amplitudes at the centre -/

def qA (j : ℕ) (x : ℚ) : ℚ := x ^ j / (x ^ 2 + 1 / 4) ^ 2
def qAd (j : ℕ) (x : ℚ) : ℚ :=
  (if 1 ≤ j then (j : ℚ) * x ^ (j - 1) / (x ^ 2 + 1 / 4) ^ 2 else 0) - 4 * x ^ (j + 1) / (x ^ 2 + 1 / 4) ^ 3

theorem qA_cast (x : ℚ) : ((qA 0 x : ℚ) : ℝ) = A0 x ∧ ((qA 1 x : ℚ) : ℝ) = A1 x ∧
    ((qA 2 x : ℚ) : ℝ) = A2 x ∧ ((qA 3 x : ℚ) : ℝ) = A3 x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qA, A0, A1, A2, A3]

theorem qAd_cast (x : ℚ) : ((qAd 0 x : ℚ) : ℝ) = Ad0 x ∧ ((qAd 1 x : ℚ) : ℝ) = Ad1 x ∧
    ((qAd 2 x : ℚ) : ℝ) = Ad2 x ∧ ((qAd 3 x : ℚ) : ℝ) = Ad3 x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [qAd, Ad0, Ad1, Ad2, Ad3] <;> ring

/-! ### `Q c` from below and `|Q′ c|` from above -/

def LrQ : ℚ := 327 / 200

/-- Lower bound of the boundary part `Σ cB_j A_j(c) cs_j(cL)`. -/
def bndLo (x : ℚ) : ℚ :=
  kLo (cB 0 * qA 0 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
    kLo (cB 1 * qA 1 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
    kLo (cB 2 * qA 2 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
    kLo (cB 3 * qA 3 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ)

def QLo (x : ℚ) : ℚ := -primeUp x + bndLo x

/-- Enclosure of `Q′ c`. -/
def qdTermLo (x wl wh lLo lHi : ℚ) : ℚ := pLo (wl * lLo) (wh * lHi) (sinLo x lLo lHi) (sinHi x lLo lHi)
def qdTermHi (x wl wh lLo lHi : ℚ) : ℚ := pHi (wl * lLo) (wh * lHi) (sinLo x lLo lHi) (sinHi x lLo lHi)

def QdLo (x : ℚ) : ℚ :=
  (qdTermLo x w2Lo w2Hi l2Lo l2Hi + qdTermLo x w3Lo w3Hi l3Lo l3Hi +
    qdTermLo x l2Lo l2Hi (2 * l2Lo) (2 * l2Hi) + qdTermLo x w5Lo w5Hi l5Lo l5Hi) +
  (kLo (cB 0 * qAd 0 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
      kLo (-(cB 0 * qA 0 x * LrQ)) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
    (kLo (cB 1 * qAd 1 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
      kLo (cB 1 * qA 1 x * LrQ) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ)) +
    (kLo (cB 2 * qAd 2 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
      kLo (-(cB 2 * qA 2 x * LrQ)) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ)) +
    (kLo (cB 3 * qAd 3 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
      kLo (cB 3 * qA 3 x * LrQ) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ)))

def QdHi (x : ℚ) : ℚ :=
  (qdTermHi x w2Lo w2Hi l2Lo l2Hi + qdTermHi x w3Lo w3Hi l3Lo l3Hi +
    qdTermHi x l2Lo l2Hi (2 * l2Lo) (2 * l2Hi) + qdTermHi x w5Lo w5Hi l5Lo l5Hi) +
  (kHi (cB 0 * qAd 0 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
      kHi (-(cB 0 * qA 0 x * LrQ)) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
    (kHi (cB 1 * qAd 1 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
      kHi (cB 1 * qA 1 x * LrQ) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ)) +
    (kHi (cB 2 * qAd 2 x) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ) +
      kHi (-(cB 2 * qA 2 x * LrQ)) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ)) +
    (kHi (cB 3 * qAd 3 x) (sinLo x LrQ LrQ) (sinHi x LrQ LrQ) +
      kHi (cB 3 * qA 3 x * LrQ) (cosLo x LrQ LrQ) (cosHi x LrQ LrQ)))

def QdAbs (x : ℚ) : ℚ := max (|QdLo x|) (|QdHi x|)

def ptOk (x : ℚ) : Bool :=
  primeOk x && scOk x l2Lo && scOk x l3Lo && scOk x (2 * l2Lo) && scOk x l5Lo && scOk x LrQ

/-- Shared facts at the centre. -/
theorem centre_facts {x : ℚ} (hx : 0 ≤ x) (hok : ptOk x = true) :
    (QLo x : ℝ) ≤ Q x ∧ (QdLo x : ℝ) ≤ Qd x ∧ Qd x ≤ QdHi x := by
  simp only [ptOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hp, h2⟩, h3⟩, h4⟩, h5⟩, hL⟩ := hok
  have L2 := log2_bounds
  have L3 := log3_bounds
  have L5 := log5_bounds
  have p2 : (0 : ℝ) < l2Lo := by norm_num [l2Lo]
  have p3 : (0 : ℝ) < l3Lo := by norm_num [l3Lo]
  have p5 : (0 : ℝ) < l5Lo := by norm_num [l5Lo]
  have pL : (0 : ℝ) < LrQ := by norm_num [LrQ]
  have e4 : Real.log 4 = 2 * Real.log 2 := log4_eq
  have S2 := sc_mem hx p2 L2.1 L2.2 h2
  have S3 := sc_mem hx p3 L3.1 L3.2 h3
  have S4 := sc_mem (l := Real.log 4) (lLo := 2 * l2Lo) (lHi := 2 * l2Hi) hx (by push_cast; linarith)
    (by rw [e4]; push_cast; linarith [L2.1]) (by rw [e4]; push_cast; linarith [L2.2]) h4
  have S5 := sc_mem hx p5 L5.1 L5.2 h5
  have SL := sc_mem (l := Lr) (lLo := LrQ) (lHi := LrQ) hx pL (by simp [LrQ, Lr]) (by simp [LrQ, Lr]) hL
  obtain ⟨qa0, qa1, qa2, qa3⟩ := qA_cast x
  obtain ⟨qd0, qd1, qd2, qd3⟩ := qAd_cast x
  have hP := P_le_primeUp hx hp
  obtain ⟨z2, z3, z4, z5⟩ := w_nonneg
  have W4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact L2
  -- weights times logs
  have wl : ∀ {w l : ℝ} {wl wh ll lh : ℚ}, (wl : ℝ) ≤ w → w ≤ wh → 0 ≤ (wl : ℝ) → (ll : ℝ) ≤ l → l ≤ lh →
      0 ≤ (ll : ℝ) → ((wl * ll : ℚ) : ℝ) ≤ w * l ∧ w * l ≤ ((wh * lh : ℚ) : ℝ) := by
    intro w l wl wh ll lh h1 h2 h3 h4 h5 h6
    push_cast
    exact ⟨mul_le_mul h1 h4 h6 (h3.trans h1), mul_le_mul h2 h5 (h6.trans h4) ((h3.trans h1).trans h2)⟩
  have m2 := wl w2_bounds.1 w2_bounds.2 z2 L2.1 L2.2 p2.le
  have m3 := wl w3_bounds.1 w3_bounds.2 z3 L3.1 L3.2 p3.le
  have m4 := wl W4.1 W4.2 z4 (l := Real.log 4) (ll := 2 * l2Lo) (lh := 2 * l2Hi)
    (by rw [e4]; push_cast; linarith [L2.1]) (by rw [e4]; push_cast; linarith [L2.2]) (by push_cast; linarith)
  have m5 := wl w5_bounds.1 w5_bounds.2 z5 L5.1 L5.2 p5.le
  have t2 := p_mem m2.1 m2.2 S2.1.1 S2.1.2
  have t3 := p_mem m3.1 m3.2 S3.1.1 S3.1.2
  have t4 := p_mem m4.1 m4.2 S4.1.1 S4.1.2
  have t5 := p_mem m5.1 m5.2 S5.1.1 S5.1.2
  -- boundary terms
  have b0 := k_mem (k := cB 0 * qA 0 x) SL.2.1 SL.2.2
  have b1 := k_mem (k := cB 1 * qA 1 x) SL.1.1 SL.1.2
  have b2 := k_mem (k := cB 2 * qA 2 x) SL.2.1 SL.2.2
  have b3 := k_mem (k := cB 3 * qA 3 x) SL.1.1 SL.1.2
  have d0 := k_mem (k := cB 0 * qAd 0 x) SL.2.1 SL.2.2
  have d0' := k_mem (k := -(cB 0 * qA 0 x * LrQ)) SL.1.1 SL.1.2
  have d1 := k_mem (k := cB 1 * qAd 1 x) SL.1.1 SL.1.2
  have d1' := k_mem (k := cB 1 * qA 1 x * LrQ) SL.2.1 SL.2.2
  have d2 := k_mem (k := cB 2 * qAd 2 x) SL.2.1 SL.2.2
  have d2' := k_mem (k := -(cB 2 * qA 2 x * LrQ)) SL.1.1 SL.1.2
  have d3 := k_mem (k := cB 3 * qAd 3 x) SL.1.1 SL.1.2
  have d3' := k_mem (k := cB 3 * qA 3 x * LrQ) SL.2.1 SL.2.2
  push_cast at b0 b1 b2 b3 d0 d0' d1 d1' d2 d2' d3 d3' t2 t3 t4 t5
  rw [qa0] at b0 d0'
  rw [qa1] at b1 d1'
  rw [qa2] at b2 d2'
  rw [qa3] at b3 d3'
  rw [qd0] at d0
  rw [qd1] at d1
  rw [qd2] at d2
  rw [qd3] at d3
  have hLr : (LrQ : ℝ) = Lr := by simp [LrQ, Lr]
  rw [hLr] at d0' d1' d2' d3'
  refine ⟨?_, ?_, ?_⟩
  · simp only [QLo, bndLo, Rat.cast_add, Rat.cast_neg]
    unfold Q
    linarith [b0.1, b1.1, b2.1, b3.1]
  · simp only [QdLo, qdTermLo, Rat.cast_add]
    unfold Qd
    linarith [t2.1, t3.1, t4.1, t5.1, d0.1, d0'.1, d1.1, d1'.1, d2.1, d2'.1, d3.1, d3'.1]
  · simp only [QdHi, qdTermHi, Rat.cast_add]
    unfold Qd
    linarith [t2.2, t3.2, t4.2, t5.2, d0.2, d0'.2, d1.2, d1'.2, d2.2, d2'.2, d3.2, d3'.2]

/-! ### `|Q″| ≤ Mhi a b` on `[a, b]` -/

theorem TT {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) (n k : ℕ) (C : ℝ) :
    |C * s ^ n / (s ^ 2 + 1 / 4) ^ k| ≤ |C| * b ^ n / (a ^ 2 + 1 / 4) ^ k := by
  have hs : 0 ≤ s := ha.trans h1
  rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg (pow_nonneg hs n) (by positivity)), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul (pow_le_pow_left₀ hs h2 n) (pow_le_pow_left₀ (by positivity) (by nlinarith) k)
    (by positivity) (pow_nonneg (hs.trans h2) n)

theorem TT1 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) (n k : ℕ) :
    |s ^ n / (s ^ 2 + 1 / 4) ^ k| ≤ |(1 : ℝ)| * b ^ n / (a ^ 2 + 1 / 4) ^ k := by
  simpa using TT ha h1 h2 n k 1

theorem bA0 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |A0 s| ≤ |(1 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 := by
  unfold A0; exact TT1 ha h1 h2 0 2

theorem bAd0 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Ad0 s| ≤ |(4 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3 := by
  unfold Ad0; rw [abs_neg]; exact TT ha h1 h2 1 3 (4 : ℝ)

theorem bAdd0 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Add0 s| ≤ |(-4 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 4 := by
  unfold Add0; exact (abs_add_le _ _).trans (add_le_add (TT ha h1 h2 0 3 (-4 : ℝ)) (TT ha h1 h2 2 4 (24 : ℝ)))

theorem bA1 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |A1 s| ≤ |(1 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 := by
  unfold A1; exact TT1 ha h1 h2 1 2

theorem bAd1 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Ad1 s| ≤ |(1 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3 := by
  unfold Ad1; exact (abs_sub _ _).trans (add_le_add (TT ha h1 h2 0 2 (1 : ℝ)) (TT ha h1 h2 2 3 (4 : ℝ)))

theorem bAdd1 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Add1 s| ≤ |(-12 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 4 := by
  unfold Add1; exact (abs_add_le _ _).trans (add_le_add (TT ha h1 h2 1 3 (-12 : ℝ)) (TT ha h1 h2 3 4 (24 : ℝ)))

theorem bA2 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |A2 s| ≤ |(1 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2 := by
  unfold A2; exact TT1 ha h1 h2 2 2

theorem bAd2 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Ad2 s| ≤ |(2 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3 := by
  unfold Ad2; exact (abs_sub _ _).trans (add_le_add (TT ha h1 h2 1 2 (2 : ℝ)) (TT ha h1 h2 3 3 (4 : ℝ)))

theorem bAdd2 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Add2 s| ≤ |(2 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(20 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 4 := by
  unfold Add2
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (TT ha h1 h2 0 2 (2 : ℝ)) (TT ha h1 h2 2 3 (20 : ℝ))))
    (TT ha h1 h2 4 4 (24 : ℝ)))

theorem bA3 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |A3 s| ≤ |(1 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 2 := by
  unfold A3; exact TT1 ha h1 h2 3 2

theorem bAd3 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Ad3 s| ≤ |(3 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 3 := by
  unfold Ad3; exact (abs_sub _ _).trans (add_le_add (TT ha h1 h2 2 2 (3 : ℝ)) (TT ha h1 h2 4 3 (4 : ℝ)))

theorem bAdd3 {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) :
    |Add3 s| ≤ |(6 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(28 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 5 / (a ^ 2 + 1 / 4) ^ 4 := by
  unfold Add3
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (TT ha h1 h2 1 2 (6 : ℝ)) (TT ha h1 h2 3 3 (28 : ℝ))))
    (TT ha h1 h2 5 4 (24 : ℝ)))

/-- The real bound for `|Q″|` on `[a, b]`. -/
noncomputable def MR (a b : ℝ) : ℝ :=
  ((w2Hi : ℝ) * l2Hi ^ 2 + w3Hi * l3Hi ^ 2 + l2Hi * (2 * l2Hi) ^ 2 + w5Hi * l5Hi ^ 2) +
    (|(cB 0 : ℝ)| * ((|(-4 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 4) + 2 * Lr * (|(4 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3) + Lr ^ 2 * (|(1 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2)) +
      |(cB 1 : ℝ)| * ((|(-12 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 4) + 2 * Lr * (|(1 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3) + Lr ^ 2 * (|(1 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2)) +
      |(cB 2 : ℝ)| * ((|(2 : ℝ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(20 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 4) + 2 * Lr * (|(2 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3) + Lr ^ 2 * (|(1 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2)) +
      |(cB 3 : ℝ)| * ((|(6 : ℝ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(28 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℝ)| * b ^ 5 / (a ^ 2 + 1 / 4) ^ 4) + 2 * Lr * (|(3 : ℝ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℝ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 3) + Lr ^ 2 * (|(1 : ℝ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 2)))

theorem Qdd_le {a b s : ℝ} (ha : 0 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) : |Qdd s| ≤ MR a b := by
  have L2 := log2_bounds
  have L3 := log3_bounds
  have L5 := log5_bounds
  obtain ⟨z2, z3, z4, z5⟩ := w_nonneg
  have W4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact L2
  have e4 : Real.log 4 = 2 * Real.log 2 := log4_eq
  have pr : ∀ {w l : ℝ} {wl wh lh : ℝ} (x : ℝ), wl ≤ w → w ≤ wh → 0 ≤ wl → 0 ≤ l → l ≤ lh →
      |w * l ^ 2 * Real.cos x| ≤ wh * lh ^ 2 := by
    intro w l wl wh lh x h1 h2 h3 h4 h5
    rw [abs_mul, abs_mul, abs_of_nonneg (h3.trans h1), abs_of_nonneg (sq_nonneg l)]
    calc w * l ^ 2 * |Real.cos x| ≤ w * l ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (mul_nonneg (h3.trans h1) (sq_nonneg l))
      _ ≤ wh * lh ^ 2 := by
          rw [mul_one]; exact mul_le_mul h2 (pow_le_pow_left₀ h4 h5 2) (sq_nonneg l) (by linarith)
  have p1 := pr (l := Real.log 2) (s * Real.log 2) w2_bounds.1 w2_bounds.2 z2 (Real.log_nonneg (by norm_num)) L2.2
  have p2 := pr (l := Real.log 3) (s * Real.log 3) w3_bounds.1 w3_bounds.2 z3 (Real.log_nonneg (by norm_num)) L3.2
  have p3 := pr (l := Real.log 4) (lh := 2 * (l2Hi : ℝ)) (s * Real.log 4) W4.1 W4.2 z4 (Real.log_nonneg (by norm_num))
    (by rw [e4]; linarith [L2.2])
  have p4 := pr (l := Real.log 5) (s * Real.log 5) w5_bounds.1 w5_bounds.2 z5 (Real.log_nonneg (by norm_num)) L5.2
  have hL : (0 : ℝ) ≤ Lr := by norm_num [Lr]
  have bd : ∀ (c A Ad Add : ℝ) (cs sn : ℝ) (Ah Adh Addh : ℝ), |cs| ≤ 1 → |sn| ≤ 1 → |A| ≤ Ah → |Ad| ≤ Adh →
      |Add| ≤ Addh → |c * (Add * cs - 2 * Ad * Lr * sn - A * Lr ^ 2 * cs)| ≤ |c| * (Addh + 2 * Lr * Adh + Lr ^ 2 * Ah) ∧
      |c * (Add * cs + 2 * Ad * Lr * sn - A * Lr ^ 2 * cs)| ≤ |c| * (Addh + 2 * Lr * Adh + Lr ^ 2 * Ah) := by
    intro c A Ad Add cs sn Ah Adh Addh hc hs hA hAd hAdd
    have m1 : |Add * cs| ≤ Addh := by
      rw [abs_mul]
      calc |Add| * |cs| ≤ Addh * 1 := mul_le_mul hAdd hc (abs_nonneg _) ((abs_nonneg _).trans hAdd)
        _ = Addh := mul_one _
    have m2 : |2 * Ad * Lr * sn| ≤ 2 * Lr * Adh := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul hAd hs (abs_nonneg _) ((abs_nonneg _).trans hAd))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
      calc |2 * Ad * Lr * sn| = 2 * Lr * (|Ad| * |sn|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hL]; ring
        _ ≤ 2 * Lr * (Adh * 1) := h
        _ = 2 * Lr * Adh := by ring
    have m3 : |A * Lr ^ 2 * cs| ≤ Lr ^ 2 * Ah := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul hA hc (abs_nonneg _) ((abs_nonneg _).trans hA)) (sq_nonneg Lr)
      calc |A * Lr ^ 2 * cs| = Lr ^ 2 * (|A| * |cs|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Lr)]; ring
        _ ≤ Lr ^ 2 * (Ah * 1) := h
        _ = Lr ^ 2 * Ah := by ring
    constructor
    · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      calc |Add * cs - 2 * Ad * Lr * sn - A * Lr ^ 2 * cs| ≤ |Add * cs| + |2 * Ad * Lr * sn| + |A * Lr ^ 2 * cs| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ _ := by linarith
    · rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      calc |Add * cs + 2 * Ad * Lr * sn - A * Lr ^ 2 * cs| ≤ |Add * cs| + |2 * Ad * Lr * sn| + |A * Lr ^ 2 * cs| :=
            (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ _ := by linarith
  have c1 := Real.abs_cos_le_one (s * Lr)
  have s1 := Real.abs_sin_le_one (s * Lr)
  have q0 := (bd (cB 0 : ℝ) (A0 s) (Ad0 s) (Add0 s) _ _ _ _ _ c1 s1 (bA0 ha h1 h2) (bAd0 ha h1 h2) (bAdd0 ha h1 h2)).1
  have q1 := (bd (cB 1 : ℝ) (A1 s) (Ad1 s) (Add1 s) _ _ _ _ _ s1 c1 (bA1 ha h1 h2) (bAd1 ha h1 h2) (bAdd1 ha h1 h2)).2
  have q2 := (bd (cB 2 : ℝ) (A2 s) (Ad2 s) (Add2 s) _ _ _ _ _ c1 s1 (bA2 ha h1 h2) (bAd2 ha h1 h2) (bAdd2 ha h1 h2)).1
  have q3 := (bd (cB 3 : ℝ) (A3 s) (Ad3 s) (Add3 s) _ _ _ _ _ s1 c1 (bA3 ha h1 h2) (bAd3 ha h1 h2) (bAdd3 ha h1 h2)).2
  unfold Qdd MR
  have e : ∀ x y z w u v p q : ℝ, |(x + y + z + w) + (u + v + p + q)| ≤
      |x| + |y| + |z| + |w| + (|u| + |v| + |p| + |q|) := fun x y z w u v p q => by
    have := abs_add_le (x + y + z + w) (u + v + p + q)
    have := abs_add_le (x + y + z) w; have := abs_add_le (x + y) z; have := abs_add_le x y
    have := abs_add_le (u + v + p) q; have := abs_add_le (u + v) p; have := abs_add_le u v
    linarith
  refine (e _ _ _ _ _ _ _ _).trans ?_
  linarith [p1, p2, p3, p4, q0, q1, q2, q3]

/-- `Mhi` in `ℚ`. -/
def MQ (a b : ℚ) : ℚ :=
  (w2Hi * l2Hi ^ 2 + w3Hi * l3Hi ^ 2 + l2Hi * (2 * l2Hi) ^ 2 + w5Hi * l5Hi ^ 2) +
    (|cB 0| * ((|(-4 : ℚ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℚ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 4) + 2 * LrQ * (|(4 : ℚ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3) + LrQ ^ 2 * (|(1 : ℚ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2)) +
      |cB 1| * ((|(-12 : ℚ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℚ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 4) + 2 * LrQ * (|(1 : ℚ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℚ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3) + LrQ ^ 2 * (|(1 : ℚ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2)) +
      |cB 2| * ((|(2 : ℚ)| * b ^ 0 / (a ^ 2 + 1 / 4) ^ 2 + |(20 : ℚ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℚ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 4) + 2 * LrQ * (|(2 : ℚ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℚ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3) + LrQ ^ 2 * (|(1 : ℚ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2)) +
      |cB 3| * ((|(6 : ℚ)| * b ^ 1 / (a ^ 2 + 1 / 4) ^ 2 + |(28 : ℚ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 3 + |(24 : ℚ)| * b ^ 5 / (a ^ 2 + 1 / 4) ^ 4) + 2 * LrQ * (|(3 : ℚ)| * b ^ 2 / (a ^ 2 + 1 / 4) ^ 2 + |(4 : ℚ)| * b ^ 4 / (a ^ 2 + 1 / 4) ^ 3) + LrQ ^ 2 * (|(1 : ℚ)| * b ^ 3 / (a ^ 2 + 1 / 4) ^ 2)))


theorem MQ_cast (a b : ℚ) : ((MQ a b : ℚ) : ℝ) = MR a b := by
  simp only [MQ, MR, LrQ, Lr]
  push_cast
  ring

/-! ### Evenness -/

theorem Q_even (t : ℝ) : Q |t| = Q t := by
  rw [Q_eq, Q_eq, P_even, B_eq, B_eq]
  have hW : Wt |t| = Wt t := by unfold Wt; rw [sq_abs]
  rw [hW]
  rcases abs_choice t with h | h <;> rw [h]
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-! ### One cell -/

def lowOk (a b s : ℚ) : Bool :=
  decide (0 ≤ a) && decide (a ≤ b) && decide (0 ≤ s) && logOk (aK ^ 2 + a ^ 2) && ptOk ((a + b) / 2) &&
    decide (11 / 10 - hpLo (a ^ 2) (a ^ 2) - QLo ((a + b) / 2) + QdAbs ((a + b) / 2) * ((b - a) / 2) +
      MQ a b * ((b - a) / 2) ^ 2 / 2 ≤ s)

/-- **One low-band cell**: `0 ≤ Wt t (ScertM 5 t − 11/10) + B t + Wt t · s` for `a ≤ |t| ≤ b`. -/
theorem low_sound {a b s : ℚ} (h : lowOk a b s = true) {t : ℝ} (h1 : (a : ℝ) ≤ |t|) (h2 : |t| ≤ b) :
    0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t + Wt t * s := by
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha, hab⟩, hs⟩, hlog⟩, hpt⟩, hchk⟩ := h
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  set c : ℚ := (a + b) / 2 with hc
  set r : ℚ := (b - a) / 2 with hr
  have hc0 : (0 : ℚ) ≤ c := by simp only [hc]; linarith
  obtain ⟨hQ, hd1, hd2⟩ := centre_facts hc0 hpt
  have hdabs : |Qd c| ≤ (QdAbs c : ℝ) := by
    unfold QdAbs; push_cast
    rw [abs_le]; constructor
    · have := neg_abs_le (QdLo c : ℝ); have := le_max_left (|(QdLo c : ℝ)|) (|(QdHi c : ℝ)|); linarith
    · have := le_abs_self (QdHi c : ℝ); have := le_max_right (|(QdLo c : ℝ)|) (|(QdHi c : ℝ)|); linarith
  have hM : ∀ x ∈ Set.Icc ((c : ℝ) - r) (c + r), |Qdd x| ≤ MR a b := by
    intro x hx
    have e1 : ((c : ℝ) - r) = a := by simp only [hc, hr]; push_cast; ring
    have e2 : ((c : ℝ) + r) = b := by simp only [hc, hr]; push_cast; ring
    rw [e1, e2] at hx
    exact Qdd_le ha' hx.1 hx.2
  have hdist : |(|t|) - (c : ℝ)| ≤ r := by
    rw [abs_le]; simp only [hc, hr]; push_cast; constructor <;> linarith
  have hT := taylor_lower hasDerivAt_Q hasDerivAt_Qd hM hdist
  rw [Q_even] at hT
  have hr0 : (0 : ℝ) ≤ r := by simp only [hr]; push_cast; linarith
  have h3 : |Qd c| * r ≤ (QdAbs c : ℝ) * r := mul_le_mul_of_nonneg_right hdabs hr0
  -- `h₊`
  have hq : ((a ^ 2 : ℚ) : ℝ) ≤ t ^ 2 := by push_cast; rw [← sq_abs t]; nlinarith
  have hh := hplus_ge_of_sq (q := a ^ 2) (by positivity) hlog hq
  have hk := (Rat.cast_le (K := ℝ)).mpr hchk
  push_cast at hk
  rw [MQ_cast] at hk
  have key : 0 ≤ hplus t - 11 / 10 + Q t + s := by
    have := hh
    linarith
  rw [Q_eq] at key
  have hW : 0 < Wt t := by unfold Wt; positivity
  rw [scertM_five]
  have : Wt t * (hplus t - 11 / 10 + (-P t + B t / Wt t) + s) =
      Wt t * (hplus t - P t - 11 / 10) + B t + Wt t * s := by field_simp; ring
  rw [← this]
  exact mul_nonneg hW.le key

end AEGIS.CvSLowBandCellL138V1

#print axioms AEGIS.CvSLowBandCellL138V1.centre_facts
#print axioms AEGIS.CvSLowBandCellL138V1.Qdd_le
#print axioms AEGIS.CvSLowBandCellL138V1.low_sound
