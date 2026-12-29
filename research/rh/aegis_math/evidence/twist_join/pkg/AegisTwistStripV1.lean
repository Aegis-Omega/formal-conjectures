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

import FormalConjecturesUtil.AegisQ20.AegisDirichletThetaV1

/-!
# A movable right edge for the quadratic-twist zero detector

The choice of a twist and the idea of using the Mellin transform of a truncated
Möbius theta series are due to Alpöge et al. (grh-lean, Analytic/QuadraticTwist).
Here the two critical-line costs are kept as independent quadratic energies.
We use an arbitrary right edge R ≥ 2, prior to choosing any density threshold.
This file imports only TWIST-02 (and hence TWIST-01 and Mathlib).
-/

open Complex Real MeasureTheory Set Filter Topology
open AegisOmega.Twist
noncomputable section

namespace AegisOmega.TwistBox

open Complex.HadamardThreeLines
open scoped ArithmeticFunction.Moebius

variable {j : Fin 2} {T R t : ℝ} {s : ℂ} {c : ℕ → ℂ}

/-- Absolute critical-line cost of one theta series. -/
def mass (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in Ioi T⁻¹, ‖thetaSeries j c t‖ / t

def mob (c : ℕ → ℂ) (n : ℕ) : ℂ := c n * μ n

def cut (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ → ℂ :=
  (Ioi T⁻¹).indicator (gaussianTheta j c)

/-- Uniform bound on a finite strip via the two endpoint Mellin integrals. -/
lemma strip_cap {f : ℝ → ℂ} {D : ℝ} (hR : 2 ≤ R)
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * Real.exp (-t)) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s : ℂ, s.re ∈ Icc (2⁻¹ : ℝ) R → ‖mellin f s‖ ≤ G := by
  let g (a x : ℝ) := Real.exp (-x) * x ^ (a - 1)
  let w x := D * (g 2⁻¹ x + g R x)
  have hi : IntegrableOn w (Ioi 0) :=
    ((Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 2⁻¹)).add
      (Real.GammaIntegral_convergent (by linarith : 0 < R))).const_mul _
  refine ⟨|∫ x in Ioi (0 : ℝ), w x|, abs_nonneg _, fun z hz ↦ ?_⟩
  refine le_trans ?_ (le_abs_self _)
  refine norm_integral_le_of_norm_le hi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
  have hb : x ^ (z.re - 1) ≤ x ^ ((2⁻¹:ℝ) - 1) + x ^ (R - 1) := by
    rcases le_total x 1 with h|h
    · exact le_add_of_le_of_nonneg
        (rpow_le_rpow_of_exponent_ge hx h (sub_le_sub hz.1 le_rfl)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (rpow_le_rpow_of_exponent_le h (sub_le_sub hz.2 le_rfl))
  exact (mul_le_mul hb (hf x hx) (norm_nonneg _) (by positivity)).trans_eq (by
    dsimp [w,g]; ring)

lemma cut_cap (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) :
    ∀ x : ℝ, 0 < x → ‖cut j c T x‖ ≤ 3 * T * Real.exp (-x) := by
  intro x hx
  by_cases h : T⁻¹ < x
  · rw [cut, indicator_of_mem (mem_Ioi.mpr h)]
    apply (summable_and_norm_gaussianTheta_le hc hx).2.trans
    rw [div_eq_mul_inv, show 3 * T * Real.exp (-x) = 3 * Real.exp (-x) * T by ring]
    exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ hx hT).mpr h.le) (by positivity)
  · simp [cut, h, show 0 ≤ 3 * T * Real.exp (-x) by positivity]

lemma cut_eq (hT : 0 < T) :
    mellin (cut j c T) s = ∫ t : ℝ in Ioi T⁻¹, (t:ℂ) ^ (s - 1) • gaussianTheta j c t := by
  rw [mellin, cut]
  have hi : (fun t : ℝ ↦ (t:ℂ) ^ (s - 1) • (Ioi T⁻¹).indicator (gaussianTheta j c) t) =
      (Ioi T⁻¹).indicator (fun t : ℝ ↦ (t:ℂ) ^ (s - 1) • gaussianTheta j c t) := by
    ext t
    by_cases h : t ∈ Ioi T⁻¹ <;> simp [h]
  rw [hi, setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (inv_pos.mpr hT).le)]

lemma mass_nonneg (j : Fin 2) (c : ℕ → ℂ) (hT : 0 < T) : 0 ≤ mass j c T :=
  setIntegral_nonneg measurableSet_Ioi fun x (hx : T⁻¹ < x) ↦
    div_nonneg (norm_nonneg _) ((inv_pos.mpr hT).trans hx).le

lemma cut_left (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) (hs : s.re = 2⁻¹) :
    ‖mellin (cut j c T) s‖ ≤ mass j c T := by
  rw [cut_eq hT]
  refine norm_integral_le_of_norm_le (integrableOn_norm_thetaSeries_div hc (inv_pos.mpr hT))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : T⁻¹ < x) ↦ ?_)
  have hx0 := (inv_pos.mpr hT).trans hx
  rw [← cpow_smul_thetaSeries s hx0, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp [hs, div_eq_mul_inv, mul_comm, Real.rpow_neg_one]

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma full_left (hn : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.val)
    (hi : χ.IsPrimitive) (hT : 0 < T) (hq : q ≤ T^2) (hs : s.re = 2⁻¹) :
    ‖gaussianMellin j s * χ.LFunction s‖ ≤ 2 * mass j (χ ·) T := by
  have h₀ : 0 < s.re := by norm_num [hs]
  obtain ⟨_, heq⟩ := hasMellin_thetaSeries_char hn hp h₀
  have ha' : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (sqrt_le_iff.mpr ⟨hT.le,hq⟩)
  rw [← heq, mellin]
  let f := thetaSeries j (fun n ↦ χ n)
  have hnorm : (∫ u in Ioi (0:ℝ), ‖(u:ℂ) ^ (s - 2⁻¹ - 1) • f u‖) =
      ∫ u in Ioi (0:ℝ), ‖f u‖ / u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [hs, div_eq_mul_inv, mul_comm, Real.rpow_neg_one]
  apply (norm_integral_le_integral_norm _).trans
  rw [hnorm, show f = thetaSeries j (fun n ↦ χ n) from rfl, integral_norm_thetaSeries_div hn hp hi, mass]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ?_ ?_ ?_) (by norm_num)
  · exact integrableOn_norm_thetaSeries_div (fun n ↦ χ.norm_le_one n) (inv_pos.mpr hT)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : T⁻¹ < x) ↦
      div_nonneg (norm_nonneg _) ((inv_pos.mpr hT).trans hx).le
  · exact Filter.Eventually.of_forall (Ioi_subset_Ioi ha')

lemma gauss_integrand (hc : ∀ n, ‖c n‖ ≤ 1) (hs : s.re = R) (ht : 0 < t) :
    ‖(t:ℂ) ^ (s - 1) • gaussianTheta j c t‖ ≤
      3 * (Real.exp (-t) * t ^ (R - 2)) := by
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, hs]
  apply (mul_le_mul_of_nonneg_left (summable_and_norm_gaussianTheta_le hc ht).2
    (Real.rpow_nonneg ht.le (R - 1))).trans_eq
  rw [show R - 2 = R - 1 - 1 by ring, Real.rpow_sub_one (y := R - 1) ht.ne']
  ring

def gammaCost (R : ℝ) : ℝ := |∫ t in Ioi (0:ℝ), 3 * (Real.exp (-t) * t ^ (R - 2))|

lemma right_L (hR : 2 ≤ R) (hs : s.re = R) :
    ‖gaussianMellin j s * χ.LFunction s‖ ≤ gammaCost R := by
  have h : 1 < s.re := by linarith
  rw [χ.LFunction_eq_LSeries h, ← mellin_gaussianTheta j (fun n ↦ χ.norm_le_one n) h]
  apply le_trans _ (le_abs_self _)
  have hi : IntegrableOn (fun t:ℝ ↦ 3 * (Real.exp (-t) * t ^ (R - 2))) (Ioi 0) := by
    rw [show R - 2 = R - 1 - 1 by ring]
    exact (Real.GammaIntegral_convergent (by linarith : 0 < R-1)).const_mul _
  exact norm_integral_le_of_norm_le hi (ae_restrict_of_forall_mem measurableSet_Ioi
    (fun _ ht ↦ gauss_integrand (fun n ↦ χ.norm_le_one n) hs ht))

lemma omitted_head (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖mellin (gaussianTheta j c) s - mellin (cut j c T) s‖ ≤ 3 * T ^ (1 - R) := by
  have hi : IntegrableOn (fun t:ℝ ↦ (t:ℂ) ^ (s - 1) • gaussianTheta j c t) (Ioi 0) := by
    have h : IntegrableOn (fun t:ℝ ↦ 3 * (Real.exp (-t) * t ^ (R - 2))) (Ioi 0) := by
      rw [show R - 2 = R - 1 - 1 by ring]
      exact (Real.GammaIntegral_convergent (by linarith : 0 < R-1)).const_mul _
    exact h.mono' ((measurable_ofReal.pow_const _).smul measurable_gaussianTheta).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi (fun _ ht ↦ gauss_integrand hc hs ht))
  rw [cut_eq hT, mellin, ← setIntegral_sdiff measurableSet_Ioi hi
    (Ioi_subset_Ioi (inv_pos.mpr hT).le), Ioi_sdiff_Ioi]
  refine (norm_setIntegral_le_of_norm_le_const (C := 3 * (T⁻¹) ^ (R - 2))
    measure_Ioc_lt_top fun x hx ↦ ?_).trans_eq ?_
  · apply (gauss_integrand hc hs hx.1).trans
    have hb : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le)
    have hx0 := hx.1
    grw [hb, one_mul, Real.rpow_le_rpow hx.1.le hx.2 (by linarith : 0 ≤ R - 2)]
  · simp [Real.volume_real_Ioc_of_le (inv_pos.mpr hT).le]
    rw [mul_assoc, ← Real.rpow_add_one (inv_pos.mpr hT).ne', Real.inv_rpow hT.le,
      ← Real.rpow_neg hT.le, show -(R-2+1) = 1-R by ring]

/-- The sign in the determinant is forced by the exact convolution with μ. -/
def errorTerm (j : Fin 2) (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) : ℂ :=
  gaussianMellin j s ^ 2 -
    (gaussianMellin j s * χ.LFunction s) * mellin (cut j (mob (χ ·)) T) s

lemma right_error (hT : 0 < T) (hR : 2 ≤ R) (hs : s.re = R) :
    ‖errorTerm j χ T s‖ ≤ 3 * gammaCost R * T ^ (1 - R) := by
  have h : 1 < s.re := by linarith
  have hn := χ.LFunction_ne_zero_of_one_le_re (.inr (ne_of_apply_ne Complex.re h.ne')) h.le
  have hi : mellin (gaussianTheta j (mob (χ ·))) s = gaussianMellin j s / χ.LFunction s := by
    rw [← mellin_thetaSeries_eq]
    exact mellin_thetaSeries_moebius χ h
  have hcancel : errorTerm j χ T s =
      gaussianMellin j s * χ.LFunction s *
      (mellin (gaussianTheta j (mob (χ ·))) s - mellin (cut j (mob (χ ·)) T) s) := by
    rw [errorTerm, hi, mul_sub, mul_assoc _ _ (_ / χ.LFunction s), mul_div_cancel₀ _ hn, sq]
  rw [hcancel, norm_mul]
  have hL := right_L (χ := χ) (j := j) hR hs
  have hM := omitted_head (j := j) (norm_mul_moebius_le_one (fun n ↦ χ.norm_le_one n)) hT hR hs
  exact (mul_le_mul hL hM (norm_nonneg _) ((norm_nonneg _).trans hL)).trans_eq (by ring)

lemma gamma_strip_cap (j : Fin 2) (hR : 2 ≤ R) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ s : ℂ, s.re ∈ Icc (2⁻¹ : ℝ) R → ‖gaussianMellin j s‖ ≤ G := by
  apply strip_cap (f := fun t ↦ (gaussianMonomial j t : ℂ)) (D := 3) hR
  intro t ht
  rw [Complex.norm_real]
  apply (norm_gaussianMonomial_le ht.le).trans
  gcongr
  exact pow_le_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)) two_ne_zero

lemma error_strip (hn : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.val)
    (hT : 0 < T) (hR : 2 ≤ R) :
    DiffContOnCl ℂ (errorTerm j χ T) (verticalStrip 2⁻¹ R) ∧
    BddAbove (norm ∘ errorTerm j χ T '' verticalClosedStrip 2⁻¹ R) := by
  have hc : ∀ n : ℕ, ‖mob (χ ·) n‖ ≤ 1 :=
    norm_mul_moebius_le_one (fun n ↦ χ.norm_le_one n)
  have hm : Measurable (cut j (mob (χ ·)) T) :=
    measurable_gaussianTheta.indicator measurableSet_Ioi
  have hpos : ∀ {s : ℂ}, s.re ∈ Icc (2⁻¹ : ℝ) R → 0 < s.re :=
    fun {_} hz ↦ lt_of_lt_of_le (by norm_num) hz.1
  constructor
  · have hgd := (gaussianMellin_differentiableOn_and_bdd (j := j)).1
    have hmd := (mellin_differentiableOn_and_bounded (cut_cap hc hT) hm).1
    have hfd := DirichletCharacter.differentiable_LFunction hn
    have hd : DifferentiableOn ℂ (errorTerm j χ T) {s : ℂ | 0 < s.re} :=
      (hgd.pow 2).sub ((hgd.mul hfd.differentiableOn).mul hmd)
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)]
    exact hd.mono (fun _ hz ↦ hpos hz)
  · obtain ⟨A, hA, ha⟩ := gamma_strip_cap j hR
    obtain ⟨B, hB, hb⟩ := strip_cap hR (fun _ ht ↦ norm_gaussianTheta_char_le hn hp ht)
    obtain ⟨D, _, hd⟩ := strip_cap hR (cut_cap (j := j) hc hT)
    refine ⟨A ^ 2 + B * D, Set.forall_mem_image.mpr fun s hs ↦ ?_⟩
    change ‖errorTerm j χ T s‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_mul, ← mellin_gaussianTheta_char hn hp (hpos hs)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (ha _ hs) 2)
      (mul_le_mul (hb _ hs) (hd _ hs) (norm_nonneg _) hB)

def energy (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  mass j c T ^ 2 + mass j (mob c) T ^ 2

lemma left_error {G : ℝ} (hG : ‖gaussianMellin j s‖ ≤ G)
    (hn : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.val) (hi : χ.IsPrimitive)
    (hT : 0 < T) (hq : q ≤ T^2) (hs : s.re = 2⁻¹) :
    ‖errorTerm j χ T s‖ ≤ G ^ 2 + energy j (χ ·) T := by
  have hc : ∀ n : ℕ, ‖mob (χ ·) n‖ ≤ 1 :=
    norm_mul_moebius_le_one (fun n ↦ χ.norm_le_one n)
  apply (norm_sub_le _ _).trans
  rw [norm_pow, norm_mul]
  apply add_le_add (pow_le_pow_left₀ (norm_nonneg _) hG 2)
  apply (mul_le_mul (full_left hn hp hi hT hq hs) (cut_left (j := j) hc hT hs)
    (norm_nonneg _) (mul_nonneg zero_le_two (mass_nonneg _ _ hT))).trans
  unfold energy
  nlinarith only [sq_nonneg (mass j (χ ·) T - mass j (mob (χ ·)) T)]

/-- Fraction of the distance to the critical line recovered by the right edge. -/
def gain (R : ℝ) : ℝ := (R - 1) / (R - 2⁻¹)

lemma gain_pos (hR : 2 ≤ R) : 0 < gain R :=
  div_pos (by linarith) (by linarith)

lemma energy_nonneg (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : 0 ≤ energy j c T := by
  unfold energy; positivity

/-- A pointwise bound, uniform in the whole strip and in the height.
There is no exceptional-set threshold or smallness assumption on the energy. -/
theorem zero_energy (j : Fin 2) (hR : 2 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {T : ℝ} {s : ℂ},
    0 < T → q ≤ T ^ 2 → χ ≠ 1 → χ (-1) = (-1) ^ j.val → χ.IsPrimitive →
    2⁻¹ ≤ s.re → χ.LFunction s = 0 →
    ‖gaussianMellin j s‖ ^ 2 * T ^ (gain R * (s.re - 2⁻¹)) ≤
      A + energy j (χ ·) T := by
  obtain ⟨G, _, hG⟩ := gamma_strip_cap j hR
  have hg : 0 ≤ gammaCost R := abs_nonneg _
  refine ⟨G ^ 2 + 3 * gammaCost R, by positivity, ?_⟩
  intro q _ χ T s hT hq hn hp hi hleft hs
  have hr : s.re < 1 := lt_of_not_ge fun h ↦
    χ.LFunction_ne_zero_of_one_le_re (.inl hn) h hs
  let B := G ^ 2 + 3 * gammaCost R + energy j (χ ·) T
  have he := energy_nonneg j (χ ·) T
  have hB : 0 ≤ B := by unfold B; positivity
  have h₀ : ∀ z ∈ Complex.re ⁻¹' {(2⁻¹ : ℝ)}, ‖errorTerm j χ T z‖ ≤ B := by
    intro z hz
    change z.re = 2⁻¹ at hz
    apply (left_error (hG z ⟨hz.ge, by linarith⟩) hn hp hi hT hq hz).trans
    dsimp [B]; linarith
  have h₁ : ∀ z ∈ Complex.re ⁻¹' {R}, ‖errorTerm j χ T z‖ ≤ B * T ^ (1 - R) := by
    intro z hz
    apply (right_error hT hR hz).trans
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith) (by positivity)
  obtain ⟨hd, hb⟩ := error_strip hn hp hT hR
  let w := (s.re - 2⁻¹) / (R - 2⁻¹)
  have ha : ‖gaussianMellin j s‖ ^ 2 ≤ B ^ (1 - w) * (B * T ^ (1 - R)) ^ w := by
    rw [show ‖gaussianMellin j s‖ ^ 2 = ‖errorTerm j χ T s‖ by simp [errorTerm, hs]]
    exact norm_le_interp_of_mem_verticalClosedStrip' (by linarith) ⟨hleft, by linarith⟩ hd hb h₀ h₁
  refine (mul_le_mul_of_nonneg_right ha (by positivity :
    0 ≤ T ^ (gain R * (s.re - 2⁻¹)))).trans_eq ?_
  have hw : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw' : w ≤ 1 := (div_le_one (by linarith : 0 < R - 2⁻¹)).mpr (by linarith)
  rw [Real.mul_rpow hB (by positivity), ← mul_assoc, ← Real.rpow_add_of_nonneg hB
    (by linarith : 0 ≤ 1-w) hw,
    sub_add_cancel, Real.rpow_one, mul_assoc, ← Real.rpow_mul hT.le, ← Real.rpow_add hT,
    show (1 - R) * w + gain R * (s.re - 2⁻¹) = 0 by unfold gain w; ring, Real.rpow_zero, mul_one]

#print axioms zero_energy

end AegisOmega.TwistBox
end
