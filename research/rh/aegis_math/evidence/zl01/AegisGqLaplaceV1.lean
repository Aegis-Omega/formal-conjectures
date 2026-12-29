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

import AegisGqSeriesV1
import AegisIntegralLandauV1

/-!
# AEGIS Ω: the Laplace transform of the prime remainder `R_q`

Mathlib, `AegisGqSeriesV1` and `AegisIntegralLandauV1` only. With
`λ(n) = Λ(n) [n ≡ 1 mod q] (1 − (n/d))`,

* `S_r(y) = y^{−r} ∑_{1 ≤ n ≤ y} λ(n) n^{r−1}` (`r = 0, 1`),
* `R_q(x) = S_0(x) − S_1(x) − log x / φ(q) − Re G_q(1)`,

for an odd prime `d`, `q ≥ 1` coprime to `d` and `Re s > 2`:

`∫_{v>0} R_q(e^v) e^{(1−s)v} dv = (G_q(s)/s − Re G_q(1)) / (s − 1)`.

Inputs: Mathlib's Abel summation `LSeries_eq_mul_integral'`, the substitution
`integral_comp_exp_Ioi`, `integral_exp_mul_complex_Ioi`; AEGIS's `LSeries_lamK` (ZL-08a) and
`IntegralLandau.hasDerivAt_Lap` (ZL-06) for `∫ v e^{−wv} dv = w^{−2}`.
-/

namespace AegisOmega.GqAnalytic
open Complex Set MeasureTheory Filter Topology ArithmeticFunction
noncomputable section

variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

omit [NeZero q] in
lemma abs_lamK_le (n : ℕ) : |lamK d q n| ≤ 2 * Λ n := by
  have h0 := vonMangoldt.residueClass_nonneg (q := q) (1 : ZMod q) n
  have h1 := vonMangoldt.residueClass_le (q := q) (1 : ZMod q) n
  have hc : |(chiK d n : ℝ)| ≤ 1 := by
    by_cases h : ((n : ZMod d)) = 0
    · simp [chiK, h]
    · rcases quadraticChar_dichotomy h with h1 | h1 <;> simp [chiK, h1]
  have h2 : |1 - (chiK d n : ℝ)| ≤ 2 := by
    rw [abs_le] at hc ⊢; constructor <;> linarith
  rw [lamK, abs_mul, abs_of_nonneg h0]
  calc _ ≤ Λ n * 2 := mul_le_mul h1 h2 (abs_nonneg _) vonMangoldt_nonneg
    _ = _ := by ring

omit [NeZero q] in
lemma term_le (r k : ℕ) : |lamK d q k / k * (k:ℝ) ^ r| ≤ 2 * (k:ℝ) ^ r := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [lamK]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hl : Λ k ≤ k := vonMangoldt_le_log.trans (Real.log_le_self hk'.le)
  rw [abs_mul, abs_div, abs_of_pos hk', abs_of_nonneg (pow_nonneg hk'.le r)]
  have : |lamK d q k| / k ≤ 2 := by
    rw [div_le_iff₀ hk']; linarith [abs_lamK_le d (q := q) k]
  exact mul_le_mul_of_nonneg_right this (pow_nonneg hk'.le r)

/-- `y^{−r} ∑_{1 ≤ n ≤ y} λ(n) n^{r−1}`. -/
def lamSum (q r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, lamK d q n / n * (n:ℝ) ^ r) / y ^ r

/-- `R_q(x) = S_0(x) − S_1(x) − log x / φ(q) − Re G_q(1)`. -/
def primeRem (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  lamSum d q 0 x - lamSum d q 1 x - Real.log x / Nat.totient q - (Gq d q 1).re

omit [NeZero q] in
lemma abs_partial_le (r : ℕ) (m : ℕ) :
    |∑ n ∈ Finset.Icc 1 m, lamK d q n / n * (n:ℝ) ^ r| ≤ 2 * (m:ℝ) ^ (r + 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ n ∈ Finset.Icc 1 m, |lamK d q n / n * (n:ℝ) ^ r| ≤ 2 * (m:ℝ) ^ r := by
    intro n hn
    have hnm : (n:ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    exact (term_le d r n).trans (by gcongr)
  refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
  rw [Nat.card_Icc, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  rw [pow_succ]; nlinarith [show (0:ℝ) ≤ (m:ℝ)^r by positivity]

omit [NeZero q] in
lemma abs_lamSum_le (r : ℕ) {y : ℝ} (hy : 1 ≤ y) : |lamSum d q r y| ≤ 2 * y := by
  have hy0 : 0 < y := by linarith
  have hf : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
  rw [lamSum, abs_div, abs_of_pos (pow_pos hy0 r), div_le_iff₀ (pow_pos hy0 r)]
  refine (abs_partial_le d r ⌊y⌋₊).trans ?_
  rw [pow_succ, ← mul_assoc, mul_comm (2 * y), ← mul_assoc]
  have : (⌊y⌋₊ : ℝ) ^ r ≤ y ^ r := by gcongr
  nlinarith [show (0:ℝ) ≤ (⌊y⌋₊ : ℝ) ^ r by positivity, show (0:ℝ) ≤ (⌊y⌋₊ : ℝ) by positivity]

lemma cpow_exp (x : ℝ) (w : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ w = cexp (x * w) := by
  rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), mul_comm]

omit [NeZero q] in
lemma measurable_lamSum (r : ℕ) : Measurable (fun v => lamSum d q r (Real.exp v)) := by
  unfold lamSum
  exact ((measurable_from_nat (f := fun m : ℕ =>
    ∑ n ∈ Finset.Icc 1 m, lamK d q n / n * (n:ℝ) ^ r)).comp
    (Nat.measurable_floor.comp Real.measurable_exp)).div (Real.measurable_exp.pow_const r)

omit [NeZero q] in
lemma integrable_lamSum (r : ℕ) {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ => (lamSum d q r (Real.exp v) : ℂ) * cexp ((1 - s) * v)) (Ioi 0) := by
  have hi := (exp_neg_integrableOn_Ioi 0 (b := s.re - 2) (by linarith)).const_mul 2
  refine hi.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp (measurable_lamSum d r)).mul
      (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv1 : 1 ≤ Real.exp v := Real.one_le_exp (le_of_lt hv)
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have hre : ((1 - s) * (v:ℂ)).re = (1 - s.re) * v := by simp [Complex.mul_re]
    rw [hre]
    calc |lamSum d q r (Real.exp v)| * Real.exp ((1 - s.re) * v)
        ≤ (2 * Real.exp v) * Real.exp ((1 - s.re) * v) :=
          mul_le_mul_of_nonneg_right (abs_lamSum_le d r hv1) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(s.re - 2) * v) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Abel summation and `t = e^v`: `∫ S_r(e^v) e^{(1−s)v} dv = L(λ, s) / (s − 1 + r)`. -/
lemma integral_lamSum (r : ℕ) {s : ℂ} (hs : 2 < s.re) :
    ∫ v in Ioi (0:ℝ), (lamSum d q r (Real.exp v) : ℂ) * cexp ((1 - s) * v) =
      LSeries (fun n => (lamK d q n : ℂ)) s / (s - 1 + r) := by
  set z : ℂ := s - 1 + r with hz
  have hzre : ((r + 1 : ℕ) : ℝ) < z.re := by
    simp only [hz, add_re, sub_re, one_re, natCast_re]; push_cast; linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; linarith [show (0:ℝ) ≤ ((r+1 : ℕ) : ℝ) by positivity]
  let f : ℕ → ℂ := fun k => ((lamK d q k / k * (k:ℝ) ^ r : ℝ) : ℂ)
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ ((r + 1 : ℕ) : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      abs_of_nonneg (by positivity)]
    have hb : ∀ k ∈ Finset.Icc 1 n, ‖f k‖ ≤ 2 * (n:ℝ) ^ r := by
      intro k hk
      have hkn : (k:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (term_le d r k).trans (by gcongr)
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right, pow_succ]
    nlinarith [show (0:ℝ) ≤ (n:ℝ)^r by positivity]
  have hab := LSeries_eq_mul_integral' f (by positivity) hzre hO
  have hL : LSeries f z = LSeries (fun n => (lamK d q n : ℂ)) s := by
    simp only [LSeries]
    congr 1; funext n
    simp only [LSeries.term_def]
    split_ifs with hn
    · rfl
    · have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [f, hz]
      rw [cpow_add _ _ hn', cpow_sub _ _ hn', cpow_one, cpow_natCast]
      push_cast
      field_simp
  have hcv : ∫ t in Ioi (1:ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t:ℂ) ^ (-(z + 1)) =
      ∫ v in Ioi (0:ℝ), (lamSum d q r (Real.exp v) : ℂ) * cexp ((1 - s) * v) := by
    have := integral_comp_exp_Ioi
      (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t:ℂ) ^ (-(z + 1))) 0
    rw [Real.exp_zero] at this
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [Complex.real_smul, cpow_exp, lamSum, f]
    push_cast
    rw [← Complex.exp_nat_mul, div_mul_eq_mul_div,
      eq_div_iff (Complex.exp_ne_zero _)]
    have hE : cexp (v:ℂ) * cexp ((v:ℂ) * -(z + 1)) * cexp ((r:ℂ) * v) = cexp ((1 - s) * v) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; simp only [hz]; ring
    rw [← hE]
    ring
  rw [← hcv, ← hL, hab]
  field_simp

/-- `∫_{v>0} e^{(1−s)v} dv = 1/(s − 1)` and `∫_{v>0} v e^{(1−s)v} dv = 1/(s − 1)^2`. -/
lemma integral_exp_one {s : ℂ} (hs : 1 < s.re) :
    ∫ v in Ioi (0:ℝ), cexp ((1 - s) * v) = 1 / (s - 1) := by
  rw [integral_exp_mul_complex_Ioi (by simp; linarith) 0]
  have : 1 - s ≠ 0 := sub_ne_zero.2 (fun h => by rw [← h, one_re] at hs; exact lt_irrefl _ hs)
  have : s - 1 ≠ 0 := sub_ne_zero.2 (fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs)
  simp; field_simp; ring

lemma integral_v_exp {s : ℂ} (hs : 1 < s.re) :
    ∫ v in Ioi (0:ℝ), (v:ℂ) * cexp ((1 - s) * v) = 1 / (s - 1) ^ 2 := by
  open AegisOmega.IntegralLandau in
  have hh : ∀ v : ℝ, (0:ℝ) ≤ (fun _ => (1:ℝ)) v := fun _ => zero_le_one
  have hint : ∀ σ : ℝ, 0 < σ →
      IntegrableOn (fun v => (fun _ => (1:ℝ)) v * Real.exp (-(σ * v))) (Ioi 0) := by
    intro σ hσ
    simpa [neg_mul] using exp_neg_integrableOn_Ioi 0 hσ
  set z : ℂ := s - 1
  have hz : 0 < z.re := by simp [z]; linarith
  have hd := IntegralLandau.hasDerivAt_Lap hh measurable_const hint 0 hz
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hev : IntegralLandau.Lap (fun _ => (1:ℝ)) 0 =ᶠ[𝓝 z] fun w => w⁻¹ := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw' : (-w).re < 0 := by simp at hw ⊢; exact hw
    simp only [IntegralLandau.Lap, pow_zero, one_mul, Complex.ofReal_one]
    have := integral_exp_mul_complex_Ioi hw' 0
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
    rw [show (fun v : ℝ => cexp (-(w * v))) = fun v : ℝ => cexp (-w * v) by
      funext v; ring_nf, this]
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; exact lt_irrefl _ hw
    field_simp
  have hinv : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z :=
    hasDerivAt_inv (fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz)
  have huniq := (hd.congr_of_eventuallyEq hev.symm).unique hinv
  simp only [IntegralLandau.Lap, zero_add, pow_one, Complex.ofReal_one, mul_one] at huniq
  have : ∫ v in Ioi (0:ℝ), (v:ℂ) * cexp ((1 - s) * v) =
      -∫ v in Ioi (0:ℝ), -(v:ℂ) * cexp (-(z * v)) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [z]; ring_nf
  rw [this, huniq]
  simp [z]

/-- **ZL-08b.** The Laplace transform of `R_q(e^v)` at `s − 1`. -/
theorem integral_primeRem (hd2 : d ≠ 2) (hcop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v in Ioi (0:ℝ), (primeRem d q (Real.exp v) : ℂ) * cexp ((1 - s) * v) =
      (Gq d q s / s - (Gq d q 1).re) / (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 (fun h => by rw [h, one_re] at hs1; exact lt_irrefl _ hs1)
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  set c : ℂ := ((Gq d q 1).re : ℂ)
  have hJ0 : IntegrableOn (fun v : ℝ => cexp ((1 - s) * v)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [integral_exp_one hs1]; simp [hsub])
  have hJ1 : IntegrableOn (fun v : ℝ => (v:ℂ) * cexp ((1 - s) * v)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [integral_v_exp hs1]; simp [hsub])
  have hsplit : ∀ v : ℝ, (primeRem d q (Real.exp v) : ℂ) * cexp ((1 - s) * v) =
      (lamSum d q 0 (Real.exp v) : ℂ) * cexp ((1 - s) * v) -
      (lamSum d q 1 (Real.exp v) : ℂ) * cexp ((1 - s) * v) -
      (Nat.totient q : ℂ)⁻¹ * ((v:ℂ) * cexp ((1 - s) * v)) - c * cexp ((1 - s) * v) := by
    intro v
    simp only [primeRem, Real.log_exp, c]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => hsplit v)]
  rw [integral_sub, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_lamSum d 0 hs, integral_lamSum d 1 hs, integral_v_exp hs1, integral_exp_one hs1,
    LSeries_lamK d hd2 hcop hs1]
  · simp only [Nat.cast_zero, add_zero, Nat.cast_one, sub_add_cancel]
    field_simp
    ring
  · exact (integrable_lamSum d 0 hs)
  · exact (integrable_lamSum d 1 hs)
  · exact ((integrable_lamSum d 0 hs).sub (integrable_lamSum d 1 hs))
  · exact hJ1.const_mul _
  · exact (((integrable_lamSum d 0 hs).sub (integrable_lamSum d 1 hs)).sub (hJ1.const_mul _))
  · exact hJ0.const_mul _

end
end AegisOmega.GqAnalytic

#print axioms AegisOmega.GqAnalytic.integral_primeRem
