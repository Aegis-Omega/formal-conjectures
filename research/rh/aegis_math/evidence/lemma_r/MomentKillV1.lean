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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Lemma R, step R4: the two Weil moments under a contraction, and their correction

In log coordinates `G v = g (e^v) e^{v/2}` the two moment conditions of a Weil test,
`∫ g = 0` and `∫ g / x = 0`, read `mom (1/2) G = 0` and `mom (-1/2) G = 0` with
`mom c G = ∫ G v · e^{c v}` (paper identification; not used below).

* `mom_dil`: `mom c (G (·/s)) = s · mom (c s) G`.
* `mom_dil_le`: if `G` vanishes for `|v| > M` and `mom c G = 0`, then for `0 < s ≤ 1`
  `‖mom c (G (·/s))‖ ≤ s (1 - s) · |c| M e^{|c| M} · ∫ ‖G‖`.
* `exists_biorthogonal`: for every `r > 0` there are smooth `φp`, `φm` with compact support in
  `(-r, r)` and `mom (±1/2)` biorthogonal.
* `kill_moments`: `G - mom (1/2) G · φp - mom (-1/2) G · φm` has both moments zero.

The correction is `O(1 - s)` times the `L¹` norm of `G`, with constants that depend only on `M`
and on the fixed pair `φp`, `φm`.
-/

open MeasureTheory Set Real
open scoped ContDiff

namespace AEGIS.MomentKillV1

/-- Exponential moment `∫ G v · e^{c v}`. -/
noncomputable def mom (c : ℝ) (G : ℝ → ℂ) : ℂ := ∫ v, G v * ((Real.exp (c * v) : ℝ) : ℂ)

lemma exp_sub_exp_le_of_le {a b : ℝ} (_h : a ≤ b) : exp b - exp a ≤ (b - a) * exp b := by
  have h1 := add_one_le_exp (a - b)
  have e : exp b * exp (a - b) = exp a := by rw [← exp_add]; congr 1; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos b).le]

theorem abs_exp_sub_exp_le (a b : ℝ) : |exp a - exp b| ≤ |a - b| * exp (max a b) := by
  rcases le_total a b with hab | hab
  · have hle := exp_le_exp.mpr hab
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right hab]
    have := exp_sub_exp_le_of_le hab
    linarith
  · have hle := exp_le_exp.mpr hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_left hab]
    exact exp_sub_exp_le_of_le hab

lemma continuous_cexp_mul (a : ℝ) : Continuous fun v : ℝ => ((Real.exp (a * v) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_exp.comp (continuous_const.mul continuous_id))

lemma integrable_mul_exp {G : ℝ → ℂ} {M : ℝ} (hG : Integrable G) (h0 : ∀ v, M < |v| → G v = 0)
    (a : ℝ) : Integrable (fun v => G v * ((Real.exp (a * v) : ℝ) : ℂ)) := by
  refine Integrable.mono' (hG.norm.const_mul (exp (|a| * M))) ?_ ?_
  · exact hG.aestronglyMeasurable.mul (continuous_cexp_mul a).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    by_cases hv : M < |v|
    · rw [h0 v hv, norm_zero, zero_mul]; positivity
    · have hv' := not_lt.mp hv
      have : exp (a * v) ≤ exp (|a| * M) := exp_le_exp.mpr (by
        calc a * v ≤ |a * v| := le_abs_self _
          _ = |a| * |v| := abs_mul _ _
          _ ≤ |a| * M := mul_le_mul_of_nonneg_left hv' (abs_nonneg _))
      calc ‖G v‖ * exp (a * v) ≤ ‖G v‖ * exp (|a| * M) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = exp (|a| * M) * ‖G v‖ := mul_comm _ _

/-- Moment of a contraction. -/
theorem mom_dil (G : ℝ → ℂ) {s : ℝ} (hs : 0 < s) (c : ℝ) :
    mom c (fun v => G (v / s)) = (s : ℂ) * mom (c * s) G := by
  unfold mom
  have hs' := hs.ne'
  have e : (fun v => G (v / s) * ((Real.exp (c * v) : ℝ) : ℂ)) =
      fun v => (fun w => G w * ((Real.exp (c * s * w) : ℝ) : ℂ)) (v / s) := by
    funext v
    have : c * s * (v / s) = c * v := by field_simp
    dsimp only
    rw [this]
  rw [e, Measure.integral_comp_div (fun w => G w * ((Real.exp (c * s * w) : ℝ) : ℂ)) s,
    abs_of_pos hs, Complex.real_smul]

/-- R4a: the moment of a contraction of a moment-zero function is `O(s (1 - s))`. -/
theorem mom_dil_le {G : ℝ → ℂ} {M c s : ℝ} (hG : Integrable G) (h0 : ∀ v, M < |v| → G v = 0)
    (hs : 0 < s) (hs1 : s ≤ 1) (hmom : mom c G = 0) :
    ‖mom c (fun v => G (v / s))‖ ≤
      s * ((1 - s) * (|c| * M * exp (|c| * M)) * ∫ v, ‖G v‖) := by
  have key : mom (c * s) G = mom (c * s) G - mom c G := by rw [hmom, sub_zero]
  rw [mom_dil G hs, key, mom, mom,
    ← integral_sub (integrable_mul_exp hG h0 _) (integrable_mul_exp hG h0 _),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  apply mul_le_mul_of_nonneg_left _ hs.le
  rw [← MeasureTheory.integral_const_mul]
  refine norm_integral_le_of_norm_le (hG.norm.const_mul _)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  by_cases hv : M < |v|
  · rw [h0 v hv, norm_zero, zero_mul, mul_zero]
  · have hv' := not_lt.mp hv
    have hM : 0 ≤ M := (abs_nonneg v).trans hv'
    have hcv : |c| * |v| ≤ |c| * M := mul_le_mul_of_nonneg_left hv' (abs_nonneg c)
    have hmax : max (c * s * v) (c * v) ≤ |c| * M := by
      refine max_le ?_ ?_
      · calc c * s * v ≤ |c * s * v| := le_abs_self _
          _ = |c| * |v| * s := by rw [abs_mul, abs_mul, abs_of_pos hs]; ring
          _ ≤ |c| * |v| * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
          _ ≤ |c| * M := by linarith
      · calc c * v ≤ |c * v| := le_abs_self _
          _ = |c| * |v| := abs_mul _ _
          _ ≤ |c| * M := hcv
    have hdiff : |c * s * v - c * v| ≤ (1 - s) * (|c| * M) := by
      have : c * s * v - c * v = -((1 - s) * (c * v)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith), abs_mul]
      exact mul_le_mul_of_nonneg_left hcv (by linarith)
    have hexp := abs_exp_sub_exp_le (c * s * v) (c * v)
    have hb : |exp (c * s * v) - exp (c * v)| ≤ (1 - s) * (|c| * M * exp (|c| * M)) := by
      calc |exp (c * s * v) - exp (c * v)| ≤ |c * s * v - c * v| * exp (max (c * s * v) (c * v)) :=
            hexp
        _ ≤ ((1 - s) * (|c| * M)) * exp (|c| * M) :=
            mul_le_mul hdiff (exp_le_exp.mpr hmax) (exp_pos _).le (by
              have : 0 ≤ 1 - s := by linarith
              positivity)
        _ = (1 - s) * (|c| * M * exp (|c| * M)) := by ring
    calc ‖G v‖ * |exp (c * s * v) - exp (c * v)| ≤
        ‖G v‖ * ((1 - s) * (|c| * M * exp (|c| * M))) :=
          mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = (1 - s) * (|c| * M * exp (|c| * M)) * ‖G v‖ := mul_comm _ _

/-! ## A biorthogonal pair of bumps -/

/-- Real exponential moment of a bump. -/
noncomputable def bm {c : ℝ} (ψ : ContDiffBump c) (a : ℝ) : ℝ := ∫ v, ψ v * exp (a * v)

lemma continuous_exp_mul (a : ℝ) : Continuous fun v : ℝ => exp (a * v) :=
  continuous_exp.comp (continuous_const.mul continuous_id)

lemma bump_int {c : ℝ} (ψ : ContDiffBump c) (a : ℝ) :
    Integrable (fun v => ψ v * exp (a * v)) :=
  (ψ.continuous.mul (continuous_exp_mul a)).integrable_of_hasCompactSupport
    (ψ.hasCompactSupport.mul_right)

lemma bm_pos {c : ℝ} (ψ : ContDiffBump c) (a : ℝ) : 0 < bm ψ a := by
  refine integral_pos_of_integrable_nonneg_nonzero (x := c)
    (ψ.continuous.mul (continuous_exp_mul a)) (bump_int ψ a)
    (fun v => mul_nonneg (ψ.nonneg' v) (exp_pos _).le) ?_
  show ψ c * exp (a * c) ≠ 0
  rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le), one_mul]
  exact (exp_pos _).ne'

lemma lin_mom {c1 c2 : ℝ} (ψ1 : ContDiffBump c1) (ψ2 : ContDiffBump c2) (α β d a : ℝ) :
    ∫ v, (α * ψ1 v - β * ψ2 v) / d * exp (a * v) = (α * bm ψ1 a - β * bm ψ2 a) / d := by
  have e : (fun v => (α * ψ1 v - β * ψ2 v) / d * exp (a * v)) =
      fun v => (α / d) * (ψ1 v * exp (a * v)) - (β / d) * (ψ2 v * exp (a * v)) := by
    funext v; ring
  rw [e, integral_sub ((bump_int ψ1 a).const_mul _) ((bump_int ψ2 a).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, bm, bm]
  ring

lemma bm_right_lt {r : ℝ} (hr : 0 < r) (ψ : ContDiffBump (r / 2)) (hψ : ψ.rOut = r / 4) :
    bm ψ (-(1 / 2)) < bm ψ (1 / 2) := by
  rw [bm, bm, ← sub_pos, ← integral_sub (bump_int ψ _) (bump_int ψ _)]
  refine integral_pos_of_integrable_nonneg_nonzero (x := r / 2)
    ((ψ.continuous.mul (continuous_exp_mul _)).sub (ψ.continuous.mul (continuous_exp_mul _)))
    ((bump_int ψ _).sub (bump_int ψ _)) (fun v => ?_) ?_
  · show 0 ≤ ψ v * exp (1 / 2 * v) - ψ v * exp (-(1 / 2) * v)
    rw [← mul_sub]
    by_cases hv : 0 < v
    · exact mul_nonneg (ψ.nonneg' v) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
    · have hv' := not_lt.mp hv
      have : ψ v = 0 := ψ.zero_of_le_dist (by
        rw [hψ, Real.dist_eq]; exact le_abs.mpr (Or.inr (by linarith)))
      rw [this, zero_mul]
  · show ψ (r / 2) * exp (1 / 2 * (r / 2)) - ψ (r / 2) * exp (-(1 / 2) * (r / 2)) ≠ 0
    rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le), one_mul, one_mul]
    exact (sub_pos.mpr (exp_lt_exp.mpr (by linarith))).ne'

lemma bm_left_lt {r : ℝ} (hr : 0 < r) (ψ : ContDiffBump (-(r / 2))) (hψ : ψ.rOut = r / 4) :
    bm ψ (1 / 2) < bm ψ (-(1 / 2)) := by
  rw [bm, bm, ← sub_pos, ← integral_sub (bump_int ψ _) (bump_int ψ _)]
  refine integral_pos_of_integrable_nonneg_nonzero (x := -(r / 2))
    ((ψ.continuous.mul (continuous_exp_mul _)).sub (ψ.continuous.mul (continuous_exp_mul _)))
    ((bump_int ψ _).sub (bump_int ψ _)) (fun v => ?_) ?_
  · show 0 ≤ ψ v * exp (-(1 / 2) * v) - ψ v * exp (1 / 2 * v)
    rw [← mul_sub]
    by_cases hv : v < 0
    · exact mul_nonneg (ψ.nonneg' v) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))
    · have hv' := not_lt.mp hv
      have : ψ v = 0 := ψ.zero_of_le_dist (by
        rw [hψ, Real.dist_eq]; exact le_abs.mpr (Or.inl (by linarith)))
      rw [this, zero_mul]
  · show ψ (-(r / 2)) * exp (-(1 / 2) * -(r / 2)) - ψ (-(r / 2)) * exp (1 / 2 * -(r / 2)) ≠ 0
    rw [ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le), one_mul, one_mul]
    exact (sub_pos.mpr (exp_lt_exp.mpr (by linarith))).ne'

lemma comb_contDiff {c1 c2 : ℝ} (ψ1 : ContDiffBump c1) (ψ2 : ContDiffBump c2) (α β d : ℝ) :
    ContDiff ℝ ∞ fun v => (α * ψ1 v - β * ψ2 v) / d :=
  ((contDiff_const.mul ψ1.contDiff).sub (contDiff_const.mul ψ2.contDiff)).div_const d

lemma comb_tsupport {r : ℝ} (ψ1 : ContDiffBump (r / 2)) (ψ2 : ContDiffBump (-(r / 2)))
    (h1 : ψ1.rOut = r / 4) (h2 : ψ2.rOut = r / 4) (α β d : ℝ) :
    tsupport (fun v => (α * ψ1 v - β * ψ2 v) / d) ⊆
      Metric.closedBall (r / 2) (r / 4) ∪ Metric.closedBall (-(r / 2)) (r / 4) := by
  refine closure_minimal (fun v hv => ?_)
    (Metric.isClosed_closedBall.union Metric.isClosed_closedBall)
  by_contra hK
  rw [mem_union, Metric.mem_closedBall, Metric.mem_closedBall, not_or, not_le, not_le] at hK
  have z1 : ψ1 v = 0 := ψ1.zero_of_le_dist (by rw [h1]; exact hK.1.le)
  have z2 : ψ2 v = 0 := ψ2.zero_of_le_dist (by rw [h2]; exact hK.2.le)
  exact hv (by simp only [z1, z2, mul_zero, sub_zero, zero_div])

lemma balls_sub {r : ℝ} (hr : 0 < r) :
    Metric.closedBall (r / 2) (r / 4) ∪ Metric.closedBall (-(r / 2)) (r / 4) ⊆ Ioo (-r) r := by
  rintro v (hv | hv) <;> rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hv <;>
    exact ⟨by linarith [hv.1, hv.2], by linarith [hv.1, hv.2]⟩

/-- R4b: a smooth biorthogonal pair for the two Weil moments, supported in `(-r, r)`. -/
theorem exists_biorthogonal {r : ℝ} (hr : 0 < r) :
    ∃ φp φm : ℝ → ℝ, ContDiff ℝ ∞ φp ∧ ContDiff ℝ ∞ φm ∧
      HasCompactSupport φp ∧ HasCompactSupport φm ∧
      tsupport φp ⊆ Ioo (-r) r ∧ tsupport φm ⊆ Ioo (-r) r ∧
      (∫ v, φp v * exp (1 / 2 * v)) = 1 ∧ (∫ v, φp v * exp (-(1 / 2) * v)) = 0 ∧
      (∫ v, φm v * exp (1 / 2 * v)) = 0 ∧ (∫ v, φm v * exp (-(1 / 2) * v)) = 1 := by
  obtain ⟨ψ1, h1⟩ : ∃ ψ : ContDiffBump (r / 2), ψ.rOut = r / 4 :=
    ⟨⟨r / 8, r / 4, by positivity, by linarith⟩, rfl⟩
  obtain ⟨ψ2, h2⟩ : ∃ ψ : ContDiffBump (-(r / 2)), ψ.rOut = r / 4 :=
    ⟨⟨r / 8, r / 4, by positivity, by linarith⟩, rfl⟩
  have hpm := bm_pos ψ1 (-(1 / 2))
  have hqp := bm_pos ψ2 (1 / 2)
  have hlt1 := bm_right_lt hr ψ1 h1
  have hlt2 := bm_left_lt hr ψ2 h2
  obtain ⟨d, hd⟩ : ∃ d, d = bm ψ1 (1 / 2) * bm ψ2 (-(1 / 2)) - bm ψ1 (-(1 / 2)) * bm ψ2 (1 / 2) :=
    ⟨_, rfl⟩
  have hdpos : 0 < d := by rw [hd]; nlinarith
  have hK := balls_sub hr
  have hKc : IsCompact (Metric.closedBall (r / 2) (r / 4) ∪ Metric.closedBall (-(r / 2)) (r / 4)) :=
    (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have tp := comb_tsupport ψ1 ψ2 h1 h2 (bm ψ2 (-(1 / 2))) (bm ψ1 (-(1 / 2))) d
  have tm := comb_tsupport ψ1 ψ2 h1 h2 (-bm ψ2 (1 / 2)) (-bm ψ1 (1 / 2)) d
  refine ⟨fun v => (bm ψ2 (-(1 / 2)) * ψ1 v - bm ψ1 (-(1 / 2)) * ψ2 v) / d,
    fun v => (-bm ψ2 (1 / 2) * ψ1 v - -bm ψ1 (1 / 2) * ψ2 v) / d,
    comb_contDiff ψ1 ψ2 _ _ _, comb_contDiff ψ1 ψ2 _ _ _,
    hKc.of_isClosed_subset (isClosed_tsupport _) tp,
    hKc.of_isClosed_subset (isClosed_tsupport _) tm,
    tp.trans hK, tm.trans hK, ?_, ?_, ?_, ?_⟩
  · rw [lin_mom, div_eq_one_iff_eq hdpos.ne', hd]; ring
  · rw [lin_mom, div_eq_zero_iff]; left; ring
  · rw [lin_mom, div_eq_zero_iff]; left; ring
  · rw [lin_mom, div_eq_one_iff_eq hdpos.ne', hd]; ring

/-! ## Killing the two moments -/

/-- The corrected function `G - mom (1/2) G · φp - mom (-1/2) G · φm`. -/
noncomputable def kill (G : ℝ → ℂ) (φp φm : ℝ → ℝ) : ℝ → ℂ :=
  fun v => G v - mom (1 / 2) G * (φp v : ℂ) - mom (-(1 / 2)) G * (φm v : ℂ)

lemma mom_kill (G : ℝ → ℂ) {φp φm : ℝ → ℝ} (a : ℝ)
    (hG : Integrable fun v => G v * ((Real.exp (a * v) : ℝ) : ℂ))
    (hp : Integrable fun v => φp v * exp (a * v)) (hm : Integrable fun v => φm v * exp (a * v)) :
    mom a (kill G φp φm) = mom a G - mom (1 / 2) G * ((∫ v, φp v * exp (a * v) : ℝ) : ℂ) -
      mom (-(1 / 2)) G * ((∫ v, φm v * exp (a * v) : ℝ) : ℂ) := by
  have e : (fun v => kill G φp φm v * ((Real.exp (a * v) : ℝ) : ℂ)) =
      fun v => G v * ((Real.exp (a * v) : ℝ) : ℂ) -
        mom (1 / 2) G * ((φp v * exp (a * v) : ℝ) : ℂ) -
        mom (-(1 / 2)) G * ((φm v * exp (a * v) : ℝ) : ℂ) := by
    funext v; unfold kill; push_cast; ring
  have i1 : Integrable fun v => mom (1 / 2) G * ((φp v * exp (a * v) : ℝ) : ℂ) :=
    hp.ofReal.const_mul _
  have i2 : Integrable fun v => mom (-(1 / 2)) G * ((φm v * exp (a * v) : ℝ) : ℂ) :=
    hm.ofReal.const_mul _
  have i3 : Integrable fun v => G v * ((Real.exp (a * v) : ℝ) : ℂ) -
      mom (1 / 2) G * ((φp v * exp (a * v) : ℝ) : ℂ) := hG.sub i1
  rw [mom, e, integral_sub i3 i2, integral_sub hG i1, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
  rfl

/-- R4c: after the correction both Weil moments vanish. -/
theorem kill_moments (G : ℝ → ℂ) {φp φm : ℝ → ℝ}
    (hGp : Integrable fun v => G v * ((Real.exp (1 / 2 * v) : ℝ) : ℂ))
    (hGm : Integrable fun v => G v * ((Real.exp (-(1 / 2) * v) : ℝ) : ℂ))
    (hpp : Integrable fun v => φp v * exp (1 / 2 * v))
    (hpm : Integrable fun v => φp v * exp (-(1 / 2) * v))
    (hmp : Integrable fun v => φm v * exp (1 / 2 * v))
    (hmm : Integrable fun v => φm v * exp (-(1 / 2) * v))
    (b1 : (∫ v, φp v * exp (1 / 2 * v)) = 1) (b2 : (∫ v, φp v * exp (-(1 / 2) * v)) = 0)
    (b3 : (∫ v, φm v * exp (1 / 2 * v)) = 0) (b4 : (∫ v, φm v * exp (-(1 / 2) * v)) = 1) :
    mom (1 / 2) (kill G φp φm) = 0 ∧ mom (-(1 / 2)) (kill G φp φm) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [mom_kill G _ hGp hpp hmp, b1, b3]; push_cast; ring
  · rw [mom_kill G _ hGm hpm hmm, b2, b4]; push_cast; ring

/-- The size of the correction, pointwise. -/
theorem norm_kill_sub_le (G : ℝ → ℂ) (φp φm : ℝ → ℝ) (v : ℝ) :
    ‖kill G φp φm v - G v‖ ≤ ‖mom (1 / 2) G‖ * |φp v| + ‖mom (-(1 / 2)) G‖ * |φm v| := by
  have e : kill G φp φm v - G v =
      -(mom (1 / 2) G * (φp v : ℂ)) + -(mom (-(1 / 2)) G * (φm v : ℂ)) := by
    unfold kill; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- R4: contraction followed by the correction. If `G` is integrable, vanishes for `|v| > M` and
has both Weil moments zero, then for `0 < s ≤ 1` the corrected contraction has both moments zero
and its two correction coefficients are at most `s (1 - s) · (M/2) e^{M/2} · ∫ ‖G‖`. -/
theorem dil_kill {G : ℝ → ℂ} {M s : ℝ} {φp φm : ℝ → ℝ} (hG : Integrable G)
    (h0 : ∀ v, M < |v| → G v = 0) (hs : 0 < s) (hs1 : s ≤ 1)
    (hp : mom (1 / 2) G = 0) (hm : mom (-(1 / 2)) G = 0)
    (hpp : Integrable fun v => φp v * exp (1 / 2 * v))
    (hpm : Integrable fun v => φp v * exp (-(1 / 2) * v))
    (hmp : Integrable fun v => φm v * exp (1 / 2 * v))
    (hmm : Integrable fun v => φm v * exp (-(1 / 2) * v))
    (b1 : (∫ v, φp v * exp (1 / 2 * v)) = 1) (b2 : (∫ v, φp v * exp (-(1 / 2) * v)) = 0)
    (b3 : (∫ v, φm v * exp (1 / 2 * v)) = 0) (b4 : (∫ v, φm v * exp (-(1 / 2) * v)) = 1) :
    mom (1 / 2) (kill (fun v => G (v / s)) φp φm) = 0 ∧
    mom (-(1 / 2)) (kill (fun v => G (v / s)) φp φm) = 0 ∧
    ‖mom (1 / 2) (fun v => G (v / s))‖ ≤
      s * ((1 - s) * (M / 2 * exp (M / 2)) * ∫ v, ‖G v‖) ∧
    ‖mom (-(1 / 2)) (fun v => G (v / s))‖ ≤
      s * ((1 - s) * (M / 2 * exp (M / 2)) * ∫ v, ‖G v‖) := by
  have hGs : Integrable fun v => G (v / s) := by
    simpa [div_eq_mul_inv, mul_comm] using hG.comp_mul_left' (inv_ne_zero hs.ne')
  have h0s : ∀ v, M * s < |v| → G (v / s) = 0 := fun v hv => h0 _ (by
    rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs]; exact hv)
  have k := kill_moments (fun v => G (v / s)) (integrable_mul_exp hGs h0s _)
    (integrable_mul_exp hGs h0s _) hpp hpm hmp hmm b1 b2 b3 b4
  have l1 := mom_dil_le hG h0 hs hs1 hp
  have l2 := mom_dil_le hG h0 hs hs1 hm
  have a1 : |(1 / 2 : ℝ)| * M = M / 2 := by rw [abs_of_pos (by norm_num)]; ring
  have a2 : |(-(1 / 2) : ℝ)| * M = M / 2 := by rw [abs_neg, abs_of_pos (by norm_num)]; ring
  rw [a1] at l1
  rw [a2] at l2
  exact ⟨k.1, k.2, l1, l2⟩

end AEGIS.MomentKillV1

#print axioms AEGIS.MomentKillV1.abs_exp_sub_exp_le
#print axioms AEGIS.MomentKillV1.mom_dil
#print axioms AEGIS.MomentKillV1.mom_dil_le
#print axioms AEGIS.MomentKillV1.exists_biorthogonal
#print axioms AEGIS.MomentKillV1.kill_moments
#print axioms AEGIS.MomentKillV1.norm_kill_sub_le
#print axioms AEGIS.MomentKillV1.dil_kill
