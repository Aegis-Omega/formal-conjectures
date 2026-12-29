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

import AegisGqLaplaceV1

/-!
# AEGIS Ω: a one-sided bound on `R_q` continues `G_q(s)/s` to the left

Mathlib and AEGIS modules only (ZL-06, ZL-07, ZL-08). This is a conditional theorem: its
hypotheses are not proved here.

Let `d` be an odd prime and `q ≥ 1` coprime to `d`, and let `−1 < β`. Assume:

* `(hlow)` `−C e^{βv} ≤ R_q(e^v)` for every `v > 0`;
* `(hreal)` `Im G_q(1) = 0`;
* `(hzero)` no `entL ψ` and no `entL (ψ (·/d))` vanishes at a real point of `(1 + β, 1)`.

Then `g(v) = R_q(e^v) + C e^{βv}` has `g e^{−σv}` integrable for every `σ > β`, and there is an
`F` that is analytic on `Re z > β` with `F z = G_q(z + 1)/(z + 1)` for `Re z > 1`. So `G_q(s)/s`
continues analytically to `Re s > 1 + β`.

Proof: let `a` be the infimum of the `σ` with `g e^{−σv}` integrable. If `a > β`, then
`H z = (G_q(z+1)/(z+1) − Re G_q(1))/z + C/(z − β)` (with the removable point `z = 0` filled by
`dslope`) is analytic on the real segment `[a, 2]`. It equals the Laplace transform for
`Re z > 1` (ZL-08b), hence near `a` on `Re z > a` (identity theorem on a convex neighbourhood of
the segment). ZL-06 then gives integrability at some `y < a`, which is impossible.
-/

namespace AegisOmega.GqAnalytic
open Complex Set MeasureTheory Filter Topology Metric
open AegisOmega.IntegralLandau
noncomputable section

variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

/-- `G_q` is analytic wherever no `entL` in its definition vanishes. -/
lemma analyticAt_Gq_of_ne {w : ℂ}
    (hw : ∀ ψ : DirichletCharacter ℂ q, entL ψ w ≠ 0 ∧ entL (quadTwist ψ d) w ≠ 0) :
    AnalyticAt ℂ (Gq d q) w := by
  have hl : ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), entL χ w ≠ 0 →
      AnalyticAt ℂ (logDeriv (entL χ)) w := by
    intro N _ χ h
    have hf : AnalyticAt ℂ (entL χ) w := (entL_diff χ).analyticAt w
    have : logDeriv (entL χ) = fun z => deriv (entL χ) z / entL χ z := by funext z; rfl
    rw [this]; exact hf.deriv.div hf h
  have hsum : AnalyticAt ℂ (fun z => ∑ ψ : DirichletCharacter ℂ q,
      (logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z)) w := by
    have := Finset.analyticAt_fun_sum (Finset.univ : Finset (DirichletCharacter ℂ q))
      (f := fun ψ z => logDeriv (entL (quadTwist ψ d)) z - logDeriv (entL ψ) z)
      (fun ψ _ => (hl _ (hw ψ).2).sub (hl ψ (hw ψ).1))
    simpa using this
  exact (hsum.sub analyticAt_const).div_const

omit [NeZero q] in
lemma measurable_primeRem [NeZero q] : Measurable (fun v => primeRem d q (Real.exp v)) := by
  unfold primeRem
  exact (((measurable_lamSum d 0).sub (measurable_lamSum d 1)).sub
    ((Real.measurable_log.comp Real.measurable_exp).div_const _)).sub_const _

lemma integrable_primeRem {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ => (primeRem d q (Real.exp v) : ℂ) * cexp ((1 - s) * v)) (Ioi 0) := by
  have hs1 : 1 < s.re := by linarith
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 (fun h => by rw [h, one_re] at hs1; exact lt_irrefl _ hs1)
  have hJ0 : IntegrableOn (fun v : ℝ => cexp ((1 - s) * v)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [integral_exp_one hs1]; simp [hsub])
  have hJ1 : IntegrableOn (fun v : ℝ => (v:ℂ) * cexp ((1 - s) * v)) (Ioi 0) :=
    .of_integral_ne_zero (by rw [integral_v_exp hs1]; simp [hsub])
  have h := (((integrable_lamSum (q := q) d 0 hs).sub (integrable_lamSum (q := q) d 1 hs)).sub
    (hJ1.const_mul ((Nat.totient q : ℂ)⁻¹))).sub (hJ0.const_mul (((Gq d q 1).re : ℝ) : ℂ))
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp only [primeRem, Real.log_exp, Pi.sub_apply]
  push_cast
  ring

/-- **ZL-09 (conditional).** -/
theorem continuation_of_lower_bound (hd2 : d ≠ 2) (hcop : q.Coprime d) {β C : ℝ}
    (hβ : -1 < β) (hβ1 : β < 1)
    (hlow : ∀ v : ℝ, 0 < v → -(C * Real.exp (β * v)) ≤ primeRem d q (Real.exp v))
    (hreal : (Gq d q 1).im = 0)
    (hzero : ∀ x : ℝ, 1 + β < x → x < 1 → ∀ ψ : DirichletCharacter ℂ q,
      entL ψ x ≠ 0 ∧ entL (quadTwist ψ d) x ≠ 0) :
    (∀ σ : ℝ, β < σ → IntegrableOn (fun v => (primeRem d q (Real.exp v) +
        C * Real.exp (β * v)) * Real.exp (-(σ * v))) (Ioi 0)) ∧
    ∃ F : ℂ → ℂ, (∀ z : ℂ, β < z.re → AnalyticAt ℂ F z) ∧
      ∀ z : ℂ, 1 < z.re → F z = Gq d q (z + 1) / (z + 1) := by
  -- the nonnegative function
  set c : ℂ := (((Gq d q 1).re : ℝ) : ℂ) with hc
  let g0 : ℝ → ℝ := fun v => primeRem d q (Real.exp v) + C * Real.exp (β * v)
  let g : ℝ → ℝ := (Ioi (0:ℝ)).indicator g0
  have hg : ∀ v, 0 ≤ g v := by
    intro v; simp only [g, Set.indicator]; split
    · rename_i hv; have := hlow v hv; simp only [g0]; linarith
    · exact le_rfl
  have hgm : Measurable g :=
    ((measurable_primeRem d).add (measurable_const.mul
      (Real.measurable_exp.comp (measurable_id.const_mul β)))).indicator measurableSet_Ioi
  have hgg0 : ∀ v ∈ Ioi (0:ℝ), g v = g0 v := fun v hv => Set.indicator_of_mem hv g0
  -- integrability for σ > 1
  have hbig : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun v => g v * Real.exp (-(σ * v))) (Ioi 0) := by
    intro σ hσ
    have hR := (integrable_primeRem (q := q) d (s := ((σ + 1 : ℝ) : ℂ))
      (by simp; linarith)).re
    have hE := (exp_neg_integrableOn_Ioi 0 (b := σ - β) (by linarith)).const_mul C
    have hsum : IntegrableOn (fun v : ℝ =>
        RCLike.re ((primeRem d q (Real.exp v) : ℂ) * cexp ((1 - ((σ + 1 : ℝ) : ℂ)) * v)) +
          C * Real.exp (-(σ - β) * v)) (Ioi 0) := hR.add hE
    refine hsum.congr_fun (fun v hv => ?_) measurableSet_Ioi
    show _ = g v * _
    rw [hgg0 v hv]
    simp only [g0, RCLike.re_to_complex]
    have h1 : ((1 - ((σ + 1 : ℝ) : ℂ)) * (v:ℂ)) = ((-(σ * v) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : Real.exp (β * v) * Real.exp (-(σ * v)) = Real.exp (-(σ - β) * v) := by
      rw [← Real.exp_add]; ring_nf
    rw [add_mul, mul_assoc, h2]
  -- the set of good abscissae
  let A : Set ℝ := {σ | IntegrableOn (fun v => g v * Real.exp (-(σ * v))) (Ioi 0)}
  have hup : ∀ σ ∈ A, ∀ τ, σ ≤ τ → τ ∈ A := by
    intro σ hσ τ hτ
    refine hσ.mono' (by fun_prop) ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun v hv => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg v) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hv])) (hg v)
  have hall : ∀ σ : ℝ, β < σ → σ ∈ A := by
    by_contra hcon
    push Not at hcon
    obtain ⟨σ₁, hσ₁, hσ₁A⟩ := hcon
    have hlb : ∀ σ ∈ A, σ₁ ≤ σ := fun σ hσ => by
      by_contra h; exact hσ₁A (hup σ hσ σ₁ (le_of_lt (lt_of_not_ge h)))
    have hne : A.Nonempty := ⟨2, hbig 2 (by norm_num)⟩
    have hbdd : BddBelow A := ⟨σ₁, hlb⟩
    set a := sInf A with ha
    have haσ : σ₁ ≤ a := le_csInf hne hlb
    have ha2 : a ≤ 3 / 2 := csInf_le hbdd (hbig (3 / 2) (by norm_num))
    have hβa : β < a := lt_of_lt_of_le hσ₁ haσ
    have hint : ∀ σ : ℝ, a < σ → IntegrableOn (fun v => g v * Real.exp (-(σ * v))) (Ioi 0) := by
      intro σ hσ
      obtain ⟨τ, hτA, hτ⟩ := exists_lt_of_csInf_lt hne hσ
      exact hup τ hτA σ hτ.le
    -- Φ and H
    let Φ : ℂ → ℂ := fun z => Gq d q (z + 1) / (z + 1) - c
    have hΦ0 : Φ 0 = 0 := by
      simp only [Φ, zero_add, div_one, hc]
      apply Complex.ext <;> simp [hreal]
    let H : ℂ → ℂ := fun z => dslope Φ 0 z + C / (z - β)
    have hΦan : ∀ x : ℝ, β < x → AnalyticAt ℂ Φ x := by
      intro x hx
      have hw : ∀ ψ : DirichletCharacter ℂ q, entL ψ ((x:ℂ) + 1) ≠ 0 ∧
          entL (quadTwist ψ d) ((x:ℂ) + 1) ≠ 0 := by
        intro ψ
        by_cases hx1 : 1 ≤ x + 1
        · have hre : 1 ≤ ((x:ℂ) + 1).re := by simpa using hx1
          exact ⟨entL_ne_zero ψ hre, entL_ne_zero _ hre⟩
        · have := hzero (x + 1) (by linarith) (by linarith) ψ
          simpa using this
      have hf1 : AnalyticAt ℂ (fun z : ℂ => z + 1) (x:ℂ) := analyticAt_id.add analyticAt_const
      have hG : AnalyticAt ℂ (fun z => Gq d q (z + 1)) x := (analyticAt_Gq_of_ne d hw).comp_of_eq hf1 rfl
      have hx0 : (x:ℂ) + 1 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (hG.div (analyticAt_id.add analyticAt_const) hx0).sub analyticAt_const
    have hHan : ∀ x : ℝ, β < x → AnalyticAt ℂ H x := by
      intro x hx
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hΦan x hx).eventually_analyticAt
      have hdΦ : DifferentiableOn ℂ Φ (ball (x:ℂ) r) := fun z hz => (hb hz).differentiableAt.differentiableWithinAt
      have hds : DifferentiableOn ℂ (dslope Φ 0) (ball (x:ℂ) r) := by
        by_cases h0 : (0:ℂ) ∈ ball (x:ℂ) r
        · exact (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hdΦ
        · exact (differentiableOn_dslope_of_notMem h0).mpr hdΦ
      have hxβ : (x:ℂ) - β ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact (hds.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hr))).add
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hxβ)
    -- the Laplace transform equals H for Re z > 1
    have hLapH : ∀ z : ℂ, 1 < z.re → Lap g 0 z = H z := by
      intro z hz
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
      have hs2 : 2 < (z + 1).re := by simp; linarith
      have hI := integral_primeRem (q := q) d hd2 hcop hs2
      have hIi := integrable_primeRem (q := q) d hs2
      have hEi : IntegrableOn (fun v : ℝ => cexp (((β:ℂ) - z) * v)) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      have hE := integral_exp_mul_complex_Ioi (a := (β:ℂ) - z) (by simp; linarith) 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hE
      have hsplit : ∀ v ∈ Ioi (0:ℝ), ((-(v:ℂ)) ^ 0 * (g v : ℂ)) * cexp (-(z * v)) =
          (primeRem d q (Real.exp v) : ℂ) * cexp ((1 - (z + 1)) * v) +
            (C:ℂ) * cexp (((β:ℂ) - z) * v) := by
        intro v hv
        rw [hgg0 v hv]
        simp only [g0, pow_zero, one_mul]
        push_cast
        rw [add_mul, mul_assoc, ← Complex.exp_add]
        ring_nf
      simp only [Lap]
      rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hIi (hEi.const_mul _),
        integral_const_mul, hI, hE]
      simp only [H, dslope_of_ne _ hz0, slope_def_field, hΦ0, sub_zero, Φ]
      have hzβ : z - β ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hβz : (β:ℂ) - z ≠ 0 := fun h => hzβ (by rw [← neg_sub, h, neg_zero])
      rw [show z + 1 - 1 = z by ring]
      field_simp
      ring
    -- an open convex neighbourhood of the segment `[a, 2]` on which `H` is analytic
    let Sg : Set ℂ := (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) '' Icc a 2
    have hSc : IsCompact Sg := isCompact_Icc.image Complex.ofRealCLM.continuous
    have hScv : Convex ℝ Sg := (convex_Icc a 2).linear_image Complex.ofRealCLM.toLinearMap
    have hSsub : Sg ⊆ {z | AnalyticAt ℂ H z} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hHan x (lt_of_lt_of_le hβa hx.1)
    obtain ⟨δ, hδ, hδsub⟩ := hSc.exists_thickening_subset_open (isOpen_analyticAt ℂ H) hSsub
    let U : Set ℂ := thickening δ Sg ∩ {z | a < z.re}
    have hUo : IsOpen U := isOpen_thickening.inter (isOpen_lt continuous_const continuous_re)
    have hUc : IsPreconnected U := ((hScv.thickening δ).inter (convex_halfSpace_re_gt a)).isPreconnected
    have h2S : ((2:ℝ):ℂ) ∈ Sg := ⟨2, ⟨by linarith, le_rfl⟩, rfl⟩
    have h2U : ((2:ℝ):ℂ) ∈ U := ⟨self_subset_thickening hδ _ h2S, by simp; linarith⟩
    have hHU : AnalyticOnNhd ℂ H U := fun z hz => hδsub hz.1
    have hLU : AnalyticOnNhd ℂ (Lap g 0) U := by
      intro z hz
      have hzre : a < z.re := hz.2
      have hdo : DifferentiableOn ℂ (Lap g 0) {w : ℂ | a < w.re} := fun w hw =>
        (hasDerivAt_Lap hg hgm hint 0 hw).differentiableAt.differentiableWithinAt
      exact hdo.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hzre)
    have hev : Lap g 0 =ᶠ[𝓝 ((2:ℝ):ℂ)] H := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (1:ℝ) < (((2:ℝ):ℂ)).re by simp)] with w hw
      exact hLapH w hw
    have heq := hLU.eqOn_of_preconnected_of_eventuallyEq hHU hUc h2U hev
    -- apply ZL-06 at the real point `a`
    have haS : (a:ℂ) ∈ Sg := ⟨a, ⟨le_rfl, by linarith⟩, rfl⟩
    have hnear : thickening δ Sg ∈ 𝓝 (a:ℂ) :=
      isOpen_thickening.mem_nhds (self_subset_thickening hδ _ haS)
    obtain ⟨y, hya, hy⟩ := integral_landau hg hgm hint (hHan a hβa) (by
      filter_upwards [hnear] with z hz hzre
      exact (heq ⟨hz, hzre⟩).symm)
    have : a ≤ y := csInf_le hbdd hy
    linarith
  refine ⟨fun σ hσ => ?_, ?_⟩
  · exact ((hall σ hσ).congr_fun (fun v hv => by show g v * _ = _; rw [hgg0 v hv]) measurableSet_Ioi)
  · refine ⟨fun z => z * (Lap g 0 z - C / (z - β)) + c, fun z hz => ?_, fun z hz => ?_⟩
    · have hint : ∀ σ : ℝ, β < σ → IntegrableOn (fun v => g v * Real.exp (-(σ * v))) (Ioi 0) :=
        hall
      have hdo : DifferentiableOn ℂ (Lap g 0) {w : ℂ | β < w.re} := fun w hw =>
        (hasDerivAt_Lap hg hgm hint 0 hw).differentiableAt.differentiableWithinAt
      have hL := hdo.analyticAt ((isOpen_lt continuous_const continuous_re).mem_nhds hz)
      have hzβ : z - β ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      exact (analyticAt_id.mul (hL.sub (analyticAt_const.div
        (analyticAt_id.sub analyticAt_const) hzβ))).add analyticAt_const
    · -- for `Re z > 1` the Laplace transform is given by ZL-08b
      have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; linarith
      have hs2 : 2 < (z + 1).re := by simp; linarith
      have hI := integral_primeRem (q := q) d hd2 hcop hs2
      have hIi := integrable_primeRem (q := q) d hs2
      have hEi : IntegrableOn (fun v : ℝ => cexp (((β:ℂ) - z) * v)) (Ioi 0) :=
        integrableOn_exp_mul_complex_Ioi (by simp; linarith) 0
      have hE := integral_exp_mul_complex_Ioi (a := (β:ℂ) - z) (by simp; linarith) 0
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at hE
      have hsplit : ∀ v ∈ Ioi (0:ℝ), ((-(v:ℂ)) ^ 0 * (g v : ℂ)) * cexp (-(z * v)) =
          (primeRem d q (Real.exp v) : ℂ) * cexp ((1 - (z + 1)) * v) +
            (C:ℂ) * cexp (((β:ℂ) - z) * v) := by
        intro v hv
        rw [hgg0 v hv]
        simp only [g0, pow_zero, one_mul]
        push_cast
        rw [add_mul, mul_assoc, ← Complex.exp_add]
        ring_nf
      simp only [Lap]
      rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add hIi (hEi.const_mul _),
        integral_const_mul, hI, hE]
      have hzβ : z - β ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hβz : (β:ℂ) - z ≠ 0 := fun h => hzβ (by rw [← neg_sub, h, neg_zero])
      have hz1 : z + 1 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      rw [show z + 1 - 1 = z by ring]
      field_simp
      ring

end
end AegisOmega.GqAnalytic

#print axioms AegisOmega.GqAnalytic.continuation_of_lower_bound
