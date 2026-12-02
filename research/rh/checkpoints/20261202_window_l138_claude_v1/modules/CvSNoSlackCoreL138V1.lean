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
import CvSPrimeFiveV1
import CvSTraceM4SlackV1
import CvSRingBridgeV1

/-!
# The 13/8 Krein certificate needs no slack for `|t| ≥ 1090`: the cell lemma

Boundary terms `d = (0.339177562, 8.401510449, −0.006189869, −1.081455987)` (Lean convention; the low-band
certificate `verify-trace.cjs` evaluates `2 Σ d'_j t^j cs_j(tL)` with these signs), `j = (0, 1, 2, 3)`,
`L = 327/200`, `m = 11/10`, prime cutoff `M = 5` (prime powers `2, 3, 4, 5`), no hats.

* `corr_abs_le`: `|Σ_l 2 Re(d_l (it)^{j_l} e^{itL})| ≤ 2 Σ |d_l| |t|^{j_l}`.
* `corr_le_wt`: for `|t| ≥ 1090` that is at most `Wt t / 400`.
* `cellOk` / `cell_sound`: on a cell `a ≤ |t| ≤ b` with midpoint `x`, `h₊(t) ≥ hpLo(k², k²)` (`k ≤ a`), the prime sum
  is at most its rational upper bound at `x` plus the Lipschitz term `27/5 · (b − a)/2`, and the rational check
  `11/10 + 1/400 + primeUp x + 27/10 (b − a) ≤ hpLo(k², k²)` gives `0 ≤ Wt t (ScertM 5 t − 11/10) + B(t)`.

Data: the 664 cells of the operator's BigInt strip check (`verify-strip.cjs`). Not RH.
-/

open Finset Complex

namespace AEGIS.CvSNoSlackCoreL138V1

open AEGIS.CvSDigammaSeriesV1 AEGIS.CvSTauL12V1 AEGIS.CvSTauPrimeL12V1 AEGIS.CvSDiagL12V1
  AEGIS.CvSHplusBoundsV1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSPrimeFiveV1 (l5Lo l5Hi log5_bounds log4_eq w5Lo w5Hi w5_bounds s5Lo)
open AEGIS.CvSTraceM4SlackV1 (ppw_three)

/-! ### The boundary terms -/

def dR : Fin 4 → ℚ := ![339177562 / 10 ^ 9, 8401510449 / 10 ^ 9, -6189869 / 10 ^ 9,
  -1081455987 / 10 ^ 9]
def dC : Fin 4 → ℂ := fun l => ((dR l : ℚ) : ℂ)
def jB : Fin 4 → ℕ := ![0, 1, 2, 3]

/-- The boundary sum of `window_of_certificate_gram2_moment` at `L = 327/200`. -/
noncomputable def B (t : ℝ) : ℝ :=
  ∑ l, 2 * (dC l * ((I * (t : ℂ)) ^ jB l * Complex.exp (↑(t * (327 / 200)) * I))).re

theorem term_abs_le (l : Fin 4) (t : ℝ) :
    |2 * (dC l * ((I * (t : ℂ)) ^ jB l * Complex.exp (↑(t * (327 / 200)) * I))).re| ≤
      2 * (|(dR l : ℝ)| * |t| ^ jB l) := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (le_of_eq ?_)) (by norm_num)
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]
  simp only [dC, Complex.norm_ratCast]

theorem corr_abs_le (t : ℝ) : |B t| ≤ 2 * ∑ l, |(dR l : ℝ)| * |t| ^ jB l := by
  unfold B
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => term_abs_le l t)

/-- **The correction is at most `Wt/400` for `|t| ≥ 1090`.** -/
theorem corr_le_wt {t : ℝ} (ht : 1090 ≤ |t|) : |B t| ≤ Wt t / 400 := by
  refine (corr_abs_le t).trans ?_
  set x := |t| with hx
  have hx0 : 0 ≤ x := abs_nonneg t
  have ht2 : t ^ 2 = x ^ 2 := (sq_abs t).symm
  simp only [Fin.sum_univ_four, dR, jB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, pow_zero, pow_one]
  push_cast
  norm_num [abs_of_pos, abs_of_neg]
  unfold Wt
  rw [ht2]
  have h1 : (1090 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
  have h3 : 1090 * x ^ 3 ≤ x ^ 4 := by nlinarith [pow_nonneg hx0 3]
  have h2 : (1090 : ℝ) ^ 2 * x ≤ x ^ 3 := by nlinarith [pow_nonneg hx0 2, sq_nonneg x]
  have h0 : (1090 : ℝ) ^ 3 ≤ x ^ 3 := h1
  nlinarith [sq_nonneg x, pow_nonneg hx0 3, pow_nonneg hx0 4, sq_nonneg (x ^ 2)]

/-! ### The prime sum -/

/-- `cos(t log q)` for `q = 2, 3, 4, 5` from rational bounds `lLo, lHi` of `log q`. -/
def cosUp (x lLo lHi : ℚ) : ℚ := sinPiHi (x * lLo / piHi + 1 / 2) (x * lHi / piLo + 1 / 2)

def cosOk (x lLo : ℚ) : Bool := decide (|thLo (x * lLo / piHi + 1 / 2)| ≤ 2)

theorem cos_le_cosUp {x lLo lHi : ℚ} {l : ℝ} (hx : 0 ≤ x) (hl0 : 0 < (lLo : ℝ)) (hl : (lLo : ℝ) ≤ l)
    (hh : l ≤ lHi) (hok : cosOk x lLo = true) :
    Real.cos (x * l) ≤ cosUp x lLo lHi := by
  simp only [cosOk, decide_eq_true_eq] at hok
  have hπ := pi_bounds
  have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
  have hpl : (0 : ℝ) < piLo := by norm_num [piLo]
  have e : Real.cos (x * l) = Real.sin (Real.pi * (x * l / Real.pi + 1 / 2)) := by
    rw [← Real.cos_sub_pi_div_two]; congr 1; field_simp; ring
  rw [e]
  refine (sinPi_bounds ?_ ?_ hok).2
  · push_cast
    have : (x : ℝ) * lLo / piHi ≤ x * l / Real.pi := by
      rw [div_le_div_iff₀ (by linarith) Real.pi_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hl hx') hπ.2.le Real.pi_pos.le
        (mul_nonneg hx' (by linarith))
    linarith
  · push_cast
    have : (x : ℝ) * l / Real.pi ≤ x * lHi / piLo := by
      rw [div_le_div_iff₀ Real.pi_pos hpl]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hh hx') hπ.1.le hpl.le
        (mul_nonneg hx' (by linarith))
    linarith

/-- Upper bound of `w·c` from `w ∈ [wl, wh]`, `c ≤ cu`. -/
def wUp (wl wh cu : ℚ) : ℚ := if 0 ≤ cu then wh * cu else wl * cu

theorem w_mul_le {w c : ℝ} {wl wh cu : ℚ} (h1 : (wl : ℝ) ≤ w) (h2 : w ≤ wh) (hw : 0 ≤ (wl : ℝ))
    (hc : c ≤ cu) : w * c ≤ wUp wl wh cu := by
  have hw0 : 0 ≤ w := hw.trans h1
  unfold wUp
  split_ifs with h
  · push_cast
    have h' : (0 : ℝ) ≤ cu := by exact_mod_cast h
    calc w * c ≤ w * cu := mul_le_mul_of_nonneg_left hc hw0
      _ ≤ wh * cu := mul_le_mul_of_nonneg_right h2 h'
  · push_cast
    have h' : (cu : ℝ) < 0 := by push_neg at h; exact_mod_cast h
    calc w * c ≤ w * cu := mul_le_mul_of_nonneg_left hc hw0
      _ ≤ wl * cu := by nlinarith

def primeUp (x : ℚ) : ℚ :=
  wUp w2Lo w2Hi (cosUp x l2Lo l2Hi) + wUp w3Lo w3Hi (cosUp x l3Lo l3Hi) +
    wUp l2Lo l2Hi (cosUp x (2 * l2Lo) (2 * l2Hi)) + wUp w5Lo w5Hi (cosUp x l5Lo l5Hi)

def primeOk (x : ℚ) : Bool := cosOk x l2Lo && cosOk x l3Lo && cosOk x (2 * l2Lo) && cosOk x l5Lo

/-- The prime sum of `ScertM 5`. -/
noncomputable def P (t : ℝ) : ℝ :=
  ppw 1 * Real.cos (t * Real.log 2) + ppw 2 * Real.cos (t * Real.log 3) +
    ppw 3 * Real.cos (t * Real.log 4) + ppw 4 * Real.cos (t * Real.log 5)

theorem scertM_five (t : ℝ) : ScertM 5 t = hplus t - P t := by
  unfold ScertM P
  rw [AEGIS.CvSRingBridgeV1.psi_sub_log_eq_hplus]
  simp only [sum_range_succ, sum_range_zero, AEGIS.CvSHplusBoundsV1.ppw_zero, zero_mul, zero_add]
  norm_num

theorem P_even (t : ℝ) : P |t| = P t := by
  unfold P
  rcases abs_choice t with h | h <;> rw [h] <;> simp [neg_mul, Real.cos_neg]

theorem w_nonneg : (0 : ℝ) ≤ w2Lo ∧ (0 : ℝ) ≤ w3Lo ∧ (0 : ℝ) ≤ l2Lo ∧ (0 : ℝ) ≤ w5Lo := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [w2Lo, w3Lo, w5Lo, l2Lo, l3Lo, l5Lo, s2Lo, s3Lo, s5Lo]

theorem P_le_primeUp {x : ℚ} (hx : 0 ≤ x) (hok : primeOk x = true) : P x ≤ primeUp x := by
  simp only [primeOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hok
  obtain ⟨z2, z3, z4, z5⟩ := w_nonneg
  have L2 := log2_bounds
  have L3 := log3_bounds
  have L5 := log5_bounds
  have p2 : (0 : ℝ) < l2Lo := by norm_num [l2Lo]
  have p3 : (0 : ℝ) < l3Lo := by norm_num [l3Lo]
  have p5 : (0 : ℝ) < l5Lo := by norm_num [l5Lo]
  have c2 := cos_le_cosUp hx p2 L2.1 L2.2 h2
  have c3 := cos_le_cosUp hx p3 L3.1 L3.2 h3
  have c4 := cos_le_cosUp (lLo := 2 * l2Lo) (lHi := 2 * l2Hi) (l := Real.log 4) hx (by push_cast; linarith)
    (by rw [log4_eq]; push_cast; linarith [L2.1]) (by rw [log4_eq]; push_cast; linarith [L2.2]) h4
  have c5 := cos_le_cosUp hx p5 L5.1 L5.2 h5
  have W4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact L2
  unfold P primeUp
  push_cast
  have a := w_mul_le w2_bounds.1 w2_bounds.2 z2 c2
  have b := w_mul_le w3_bounds.1 w3_bounds.2 z3 c3
  have c := w_mul_le W4.1 W4.2 z4 c4
  have d := w_mul_le w5_bounds.1 w5_bounds.2 z5 c5
  push_cast at a b c d
  linarith

/-- `Σ ppw · log q ≤ 27/5` (the Lipschitz constant of `P`). -/
theorem lip_check : w2Hi * l2Hi + w3Hi * l3Hi + l2Hi * (2 * l2Hi) + w5Hi * l5Hi ≤ (27 / 5 : ℚ) := by
  decide +kernel

theorem P_lip (t y : ℝ) : |P t - P y| ≤ 27 / 5 * |t - y| := by
  have L2 := log2_bounds
  have L3 := log3_bounds
  have L5 := log5_bounds
  obtain ⟨z2, z3, z4, z5⟩ := w_nonneg
  have W4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact L2
  have hc : ∀ l : ℝ, 0 ≤ l → |Real.cos (t * l) - Real.cos (y * l)| ≤ l * |t - y| := fun l hl => by
    refine (Real.abs_cos_sub_cos_le _ _).trans (le_of_eq ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg hl, mul_comm]
  have g2 := hc _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have g3 := hc _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3))
  have g4 := hc _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4))
  have g5 := hc _ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
  have hl := (Rat.cast_le (K := ℝ)).mpr lip_check
  push_cast at hl
  have e1 : ∀ w a b : ℝ, |w * a - w * b| = |w| * |a - b| := fun w a b => by rw [← mul_sub, abs_mul]
  have q2 : |ppw 1 * Real.cos (t * Real.log 2) - ppw 1 * Real.cos (y * Real.log 2)| ≤
      w2Hi * (l2Hi * |t - y|) := by
    rw [e1, abs_of_nonneg (z2.trans w2_bounds.1)]
    exact mul_le_mul w2_bounds.2 (g2.trans (mul_le_mul_of_nonneg_right L2.2 (abs_nonneg _)))
      (abs_nonneg _) (by linarith [w2_bounds.1, w2_bounds.2])
  have q3 : |ppw 2 * Real.cos (t * Real.log 3) - ppw 2 * Real.cos (y * Real.log 3)| ≤
      w3Hi * (l3Hi * |t - y|) := by
    rw [e1, abs_of_nonneg (z3.trans w3_bounds.1)]
    exact mul_le_mul w3_bounds.2 (g3.trans (mul_le_mul_of_nonneg_right L3.2 (abs_nonneg _)))
      (abs_nonneg _) (by linarith [w3_bounds.1, w3_bounds.2])
  have q4 : |ppw 3 * Real.cos (t * Real.log 4) - ppw 3 * Real.cos (y * Real.log 4)| ≤
      l2Hi * ((2 * l2Hi) * |t - y|) := by
    rw [e1, abs_of_nonneg (z4.trans W4.1)]
    refine mul_le_mul W4.2 (g4.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
      (abs_nonneg _) (by linarith [W4.1, W4.2])
    rw [log4_eq]; linarith [L2.2]
  have q5 : |ppw 4 * Real.cos (t * Real.log 5) - ppw 4 * Real.cos (y * Real.log 5)| ≤
      w5Hi * (l5Hi * |t - y|) := by
    rw [e1, abs_of_nonneg (z5.trans w5_bounds.1)]
    exact mul_le_mul w5_bounds.2 (g5.trans (mul_le_mul_of_nonneg_right L5.2 (abs_nonneg _)))
      (abs_nonneg _) (by linarith [w5_bounds.1, w5_bounds.2])
  have hty := abs_nonneg (t - y)
  unfold P
  have e : ppw 1 * Real.cos (t * Real.log 2) + ppw 2 * Real.cos (t * Real.log 3) +
      ppw 3 * Real.cos (t * Real.log 4) + ppw 4 * Real.cos (t * Real.log 5) -
      (ppw 1 * Real.cos (y * Real.log 2) + ppw 2 * Real.cos (y * Real.log 3) +
      ppw 3 * Real.cos (y * Real.log 4) + ppw 4 * Real.cos (y * Real.log 5)) =
      (ppw 1 * Real.cos (t * Real.log 2) - ppw 1 * Real.cos (y * Real.log 2)) +
      (ppw 2 * Real.cos (t * Real.log 3) - ppw 2 * Real.cos (y * Real.log 3)) +
      (ppw 3 * Real.cos (t * Real.log 4) - ppw 3 * Real.cos (y * Real.log 4)) +
      (ppw 4 * Real.cos (t * Real.log 5) - ppw 4 * Real.cos (y * Real.log 5)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add q2 q3)) q4)) q5) |>.trans ?_
  nlinarith

/-! ### One cell -/

/-- A cell `a ≤ |t| ≤ b`, midpoint `x = (a + b)/2`, `h₊` bound from `k ≤ a`. -/
def cellOk (a b k : ℚ) : Bool :=
  decide (1090 ≤ k) && decide (k ≤ a) && decide (a ≤ b) && logOk (aK ^ 2 + k ^ 2) &&
    primeOk ((a + b) / 2) &&
    decide (11 / 10 + 1 / 400 + primeUp ((a + b) / 2) + 27 / 10 * (b - a) ≤ hpLo (k ^ 2) (k ^ 2))

/-- **One cell**: no slack is needed on `a ≤ |t| ≤ b`. -/
theorem cell_sound {a b k : ℚ} (h : cellOk a b k = true) {t : ℝ} (h1 : (a : ℝ) ≤ |t|)
    (h2 : |t| ≤ b) : 0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t := by
  simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hka⟩, hab⟩, hlog⟩, hpr⟩, hchk⟩ := h
  have hk' : (1090 : ℝ) ≤ k := by exact_mod_cast hk
  have hka' : (k : ℝ) ≤ a := by exact_mod_cast hka
  have ht : (1090 : ℝ) ≤ |t| := by linarith
  -- `h₊`
  have hq : ((k ^ 2 : ℚ) : ℝ) ≤ t ^ 2 := by
    push_cast; rw [← sq_abs t]; nlinarith
  have hh := hplus_ge_of_sq (q := k ^ 2) (by positivity) hlog hq
  -- the prime sum
  set x : ℚ := (a + b) / 2 with hxdef
  have hx0 : (0 : ℚ) ≤ x := by
    have : (0 : ℚ) ≤ a := le_trans (by norm_num) (hk.trans hka)
    simp only [hxdef]; linarith
  have hP := P_le_primeUp hx0 hpr
  have hL := P_lip |t| x
  have hdist : |(|t|) - (x : ℝ)| ≤ (b - a) / 2 := by
    rw [abs_le]; simp only [hxdef]; push_cast; constructor <;> linarith
  have hPt : P t ≤ primeUp x + 27 / 10 * (b - a) := by
    rw [← P_even t]
    have := abs_le.mp hL
    push_cast at hP ⊢
    nlinarith [this.1, this.2]
  have hc := (Rat.cast_le (K := ℝ)).mpr hchk
  push_cast at hc
  have hS : (1 / 400 : ℝ) ≤ ScertM 5 t - 11 / 10 := by
    rw [scertM_five]; push_cast at hPt; linarith
  -- the correction
  have hB := corr_le_wt ht
  have hW : 0 ≤ Wt t := by unfold Wt; positivity
  have := abs_le.mp hB
  nlinarith [this.1]

/-! ### The tail `|t| ≥ 1520` -/

theorem tail_check : logOk (aK ^ 2 + 1520 ^ 2) = true ∧
    11 / 10 + 1 / 400 + (w2Hi + w3Hi + l2Hi + w5Hi) ≤ hpLo (1520 ^ 2) (1520 ^ 2) := by
  constructor <;> decide +kernel

theorem tail_sound {t : ℝ} (ht : 1520 ≤ |t|) : 0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t := by
  obtain ⟨hlog, hchk⟩ := tail_check
  have hq : (((1520 : ℚ) ^ 2 : ℚ) : ℝ) ≤ t ^ 2 := by
    push_cast; rw [← sq_abs t]; nlinarith
  have hh := hplus_ge_of_sq (q := 1520 ^ 2) (by positivity) hlog hq
  obtain ⟨z2, z3, z4, z5⟩ := w_nonneg
  have W4 : (l2Lo : ℝ) ≤ ppw 3 ∧ ppw 3 ≤ l2Hi := by rw [ppw_three]; exact log2_bounds
  have hPt : P t ≤ w2Hi + w3Hi + l2Hi + w5Hi := by
    unfold P
    have c1 := Real.cos_le_one (t * Real.log 2)
    have c2 := Real.cos_le_one (t * Real.log 3)
    have c3 := Real.cos_le_one (t * Real.log 4)
    have c4 := Real.cos_le_one (t * Real.log 5)
    have a1 := mul_le_mul_of_nonneg_left c1 (z2.trans w2_bounds.1)
    have a2 := mul_le_mul_of_nonneg_left c2 (z3.trans w3_bounds.1)
    have a3 := mul_le_mul_of_nonneg_left c3 (z4.trans W4.1)
    have a4 := mul_le_mul_of_nonneg_left c4 (z5.trans w5_bounds.1)
    linarith [w2_bounds.2, w3_bounds.2, W4.2, w5_bounds.2]
  have hc := (Rat.cast_le (K := ℝ)).mpr hchk
  push_cast at hc
  have key : 11 / 10 + 1 / 400 + ((w2Hi : ℝ) + w3Hi + l2Hi + w5Hi) ≤ hplus t := hc.trans hh
  have hS : (1 / 400 : ℝ) ≤ ScertM 5 t - 11 / 10 := by rw [scertM_five]; linarith
  have hB := corr_le_wt (by linarith : (1090 : ℝ) ≤ |t|)
  have hW : 0 ≤ Wt t := by unfold Wt; positivity
  have := abs_le.mp hB
  nlinarith [this.1]

/-! ### A chain of cells -/

def chainOk : ℚ → List (ℚ × ℚ × ℚ) → ℚ → Bool
  | _, [], _ => false
  | a, (a', b, k) :: rest, hi => decide (a' = a) && cellOk a' b k && (decide (hi ≤ b) || chainOk b rest hi)

theorem chain_sound : ∀ {cs : List (ℚ × ℚ × ℚ)} {a hi : ℚ}, chainOk a cs hi = true →
    ∀ {t : ℝ}, (a : ℝ) ≤ |t| → |t| ≤ hi → 0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t
  | [], _, _, h, _, _, _ => by simp [chainOk] at h
  | (a', b, k) :: rest, a, hi, h, t, h1, h2 => by
      simp only [chainOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hc⟩, hr⟩ := h
      by_cases htb : |t| ≤ b
      · exact cell_sound hc h1 htb
      · rcases hr with hb | hr
        · have : (hi : ℝ) ≤ b := by exact_mod_cast hb
          exact absurd (h2.trans this) htb
        · exact chain_sound hr (not_le.mp htb).le h2

end AEGIS.CvSNoSlackCoreL138V1

#print axioms AEGIS.CvSNoSlackCoreL138V1.corr_le_wt
#print axioms AEGIS.CvSNoSlackCoreL138V1.P_lip
#print axioms AEGIS.CvSNoSlackCoreL138V1.cell_sound
#print axioms AEGIS.CvSNoSlackCoreL138V1.tail_sound
#print axioms AEGIS.CvSNoSlackCoreL138V1.chain_sound
