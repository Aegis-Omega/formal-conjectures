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

import ExplicitLogV1
import WeilWindowExhaustionV1

/-!
# Lemma R, steps R5b and R5c: the window form of the explicit side, a norm bound, an edge bound

For `G = logLift g`, with `c1 = log 8π + γ + π/2`, `wt n = 2 Λ(n+1) (n+1)^{-1/2}` and
`nL L = ⌊e^{2L}⌋₊`, put
`Q L G = archE G - c1 · E G - Σ_{n < nL L} wt n · Re ac G (log (n+1))`.

* `explicit_window`: if `LogWindowContainsV1 g L`, then
  `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) = - Q L G`. So
  `WindowArithmeticNonpositiveV1 L` says `Q L (logLift g) ≥ 0` on the moment-zero tests of window `L`.
* `Q_abs_le` (R5b): `|Q L G| ≤ CL L · N2 G`, `N2 G = E G + ∫_{(0,1]} defect G h / h dh`,
  `CL L = 12 + c1 + Σ_{n < nL L} wt n`. No window and no moment condition is assumed.
* `norm_ac_sq_le` (R5c): if `support G ⊆ [-L, L]` and `u ≤ 2L`, then
  `‖ac G u‖² ≤ (∫_{u-L}^{L} ‖G‖²) · (∫_{-L}^{L-u} ‖G‖²)`, the masses of `G` at the two edges.
-/

open MeasureTheory Set Real Filter
open scoped ComplexConjugate Topology

namespace AEGIS.ExplicitBoundV1

open AEGIS.AveragedTranslationV1 AEGIS.ArchDilationV1 AEGIS.ExplicitLogV1
open AEGIS.WeilDisjointEnergyV2 AEGIS.WeilLogCoordinateIsometryV21
open AEGIS.WeilWidthArchCorrelationV25 AEGIS.WeilWindowExhaustionV1

/-- `log 8π + γ + π/2`. -/
noncomputable def c1 : ℝ := log (8 * π) + eulerMascheroniConstant + π / 2

/-- The prime points `log (n+1)` with `n < nL L` are those in `(0, 2L]` (and `log 1 = 0`). -/
noncomputable def nL (L : ℝ) : ℕ := ⌊exp (2 * L)⌋₊

/-- `2 Λ(n+1) (n+1)^{-1/2}`. -/
noncomputable def wt (n : ℕ) : ℝ :=
  2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) * exp (-(log ((n + 1 : ℕ) : ℝ)) / 2)

noncomputable def E (G : ℝ → ℂ) : ℝ := ∫ v, ‖G v‖ ^ 2

noncomputable def primeL (L : ℝ) (G : ℝ → ℂ) : ℝ :=
  ∑ n ∈ Finset.range (nL L), wt n * (ac G (log ((n + 1 : ℕ) : ℝ))).re

/-- `-Q` is the real explicit side on window `L`. -/
noncomputable def Q (L : ℝ) (G : ℝ → ℂ) : ℝ := archE G - c1 * E G - primeL L G

noncomputable def D1 (G : ℝ → ℂ) : ℝ := ∫ h in Ioc (0 : ℝ) 1, defect G h / h

noncomputable def N2 (G : ℝ → ℂ) : ℝ := E G + D1 G

noncomputable def SL (L : ℝ) : ℝ := ∑ n ∈ Finset.range (nL L), wt n

noncomputable def CL (L : ℝ) : ℝ := 12 + c1 + SL L

lemma logLift_continuous (g : WeilCompactSmoothGV1) : Continuous (logLift g.1) := by
  unfold logLift
  have hscalar : Continuous (fun t : ℝ => (Real.exp (t / 2) : ℂ)) := by fun_prop
  exact hscalar.mul (g.2.1.continuous.comp Real.continuous_exp)

lemma logLift_hasCompactSupport (g : WeilCompactSmoothGV1) : HasCompactSupport (logLift g.1) := by
  let K : Set ℝ := Real.log '' tsupport g.1
  have hK : IsCompact K := by
    have hlog : ContinuousOn Real.log (tsupport g.1) := by
      intro x hx
      exact (Real.continuousAt_log (ne_of_gt (g.2.2.2 hx))).continuousWithinAt
    exact g.2.2.1.image_of_continuousOn hlog
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro t ht
  have hg : g.1 (Real.exp t) ≠ 0 := by
    intro hzero
    apply ht
    simp [logLift, hzero]
  exact ⟨Real.exp t, subset_tsupport _ hg, by simp⟩

lemma E_logLift (g : WeilCompactSmoothGV1) : E (logLift g.1) = energy g.1 := by
  unfold E
  simpa using shifted_logLift_sq_integral_v25 g 0

lemma ac_eq_zero_of_window {G : ℝ → ℂ} {L u : ℝ} (hG : Function.support G ⊆ Icc (-L) L)
    (hu : 2 * L < u) : ac G u = 0 := by
  unfold ac
  have h0 : (fun v => G (v + u) * star (G v)) = fun _ => 0 := by
    funext v
    by_contra h
    have h1 : G (v + u) ≠ 0 := left_ne_zero_of_mul h
    have h2 : G v ≠ 0 := fun h0 => right_ne_zero_of_mul h (by rw [h0, star_zero])
    have a1 := hG h1
    have a2 := hG h2
    simp only [mem_Icc] at a1 a2
    linarith [a1.2, a2.1]
  rw [h0, integral_zero]

/-- The explicit side on window `L` is `-Q L (logLift g)`. -/
theorem explicit_window (g : WeilCompactSmoothGV1) {L : ℝ} (hw : LogWindowContainsV1 g L) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re = -Q L (logLift g.1) := by
  have hsupp : Function.support (logLift g.1) ⊆ Icc (-L) L := (subset_tsupport _).trans hw
  have hzero : ∀ n ∉ Finset.range (nL L), WeilPrimeTermV1 (WeilAutocorrelationV1 g) n = 0 := by
    intro n hn
    have hn' : nL L ≤ n := by simpa using hn
    set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
    have hx : 0 < x := by positivity
    have hlt : exp (2 * L) < x := by
      have h1 := Nat.lt_floor_add_one (exp (2 * L))
      have h2 : ((nL L : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'
      unfold nL at h2
      rw [hxdef]; push_cast
      linarith
    have hlog : 2 * L < log x := (lt_log_iff_exp_lt hx).mpr hlt
    have hac := ac_eq_zero_of_window hsupp hlog
    have hA : WeilAutocorrelationV1 g x = 0 := by
      have h := logCorrelation_eq_autocorrelation_v25 g (log x)
      rw [exp_log hx, ← ac_eq_logCorrelation, hac] at h
      have hne : ((exp (log x / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (exp_pos _).ne'
      exact (mul_eq_zero.mp h.symm).resolve_left hne
    dsimp only [WeilPrimeTermV1]
    rw [weil_autocorrelation_reciprocal_v1 g hx, hA]
    simp
  have hsum : WeilPrimeSumV1 (WeilAutocorrelationV1 g) =
      ∑ n ∈ Finset.range (nL L), WeilPrimeTermV1 (WeilAutocorrelationV1 g) n := by
    unfold WeilPrimeSumV1
    exact tsum_eq_sum hzero
  have hterm : ∀ n, (WeilPrimeTermV1 (WeilAutocorrelationV1 g) n).re =
      wt n * (ac (logLift g.1) (log ((n + 1 : ℕ) : ℝ))).re := by
    intro n; rw [primeTerm_re]; unfold wt; ring
  rw [explicit_re_eq', hsum, Complex.re_sum]
  simp only [hterm]
  unfold Q primeL c1
  rw [E_logLift]
  ring

lemma kappa_le {h : ℝ} (hh : 0 < h) : κ h ≤ exp (-(h / 2)) * (1 + 2 * h) / (2 * h) := by
  have h1 := div_le_one_sub_exp_neg (t := 2 * h) (by linarith)
  have h2 := one_sub_exp_pos (t := 2 * h) (by linarith)
  unfold κ
  rw [div_le_iff₀ h2]
  have h3 : exp (-(h / 2)) * (1 + 2 * h) / (2 * h) * (2 * h / (1 + 2 * h)) = exp (-(h / 2)) := by
    have : (1 + 2 * h) ≠ 0 := by positivity
    have : h ≠ 0 := hh.ne'
    field_simp
  calc exp (-(h / 2)) = _ := h3.symm
    _ ≤ exp (-(h / 2)) * (1 + 2 * h) / (2 * h) * (1 - exp (-(2 * h))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)

lemma kappa_nonneg {h : ℝ} (hh : 0 < h) : 0 ≤ κ h := by
  unfold κ
  exact div_nonneg (exp_pos _).le (one_sub_exp_pos (t := 2 * h) (by linarith)).le

lemma kappa_le_inner {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : κ h ≤ 3 / 2 / h := by
  refine (kappa_le hh).trans ?_
  have he : exp (-(h / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [div_le_div_iff₀ (by positivity) hh]
  have k1 : exp (-(h / 2)) * (1 + 2 * h) ≤ 1 * 3 :=
    mul_le_mul he (by linarith) (by positivity) zero_le_one
  have k2 := mul_le_mul_of_nonneg_right k1 hh.le
  linarith

lemma kappa_le_tail {h : ℝ} (h1 : 1 ≤ h) : κ h ≤ 3 / 2 * exp (-(h / 2)) := by
  refine (kappa_le (by linarith)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [exp_pos (-(h / 2))]

lemma kappa_ge_inner {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) : 1 / (4 * h) ≤ κ h := by
  have h2 := one_sub_exp_pos (t := 2 * h) (by linarith)
  have h3 := one_sub_exp_neg_le (2 * h)
  have h4 : 1 / 2 ≤ exp (-(h / 2)) := by linarith [add_one_le_exp (-(h / 2))]
  unfold κ
  rw [le_div_iff₀ h2]
  have h5 : 1 / (4 * h) * (1 - exp (-(2 * h))) ≤ 1 / (4 * h) * (2 * h) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : 1 / (4 * h) * (2 * h) = 1 / 2 := by field_simp; ring
  linarith

lemma E_nonneg (G : ℝ → ℂ) : 0 ≤ E G := integral_nonneg fun _ => by positivity

lemma defect_le {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) (a : ℝ) :
    defect G a ≤ 4 * E G := by
  have i1 := integrable_defect_integrand hG hc a
  have iA : Integrable (fun v => ‖G (v + a)‖ ^ 2) :=
    integrable_sq (translate_cs hG hc a).1 (translate_cs hG hc a).2
  have iB := integrable_sq hG hc
  have hpt : ∀ v, ‖G (v + a) - G v‖ ^ 2 ≤ 2 * ‖G (v + a)‖ ^ 2 + 2 * ‖G v‖ ^ 2 := by
    intro v
    have h1 := norm_sub_le (G (v + a)) (G v)
    have h0 : 0 ≤ ‖G (v + a) - G v‖ := norm_nonneg _
    have h2 : ‖G (v + a) - G v‖ * ‖G (v + a) - G v‖ ≤
        (‖G (v + a)‖ + ‖G v‖) * (‖G (v + a)‖ + ‖G v‖) := mul_le_mul h1 h1 h0 (by positivity)
    nlinarith [sq_nonneg (‖G (v + a)‖ - ‖G v‖)]
  have htr : (∫ v, ‖G (v + a)‖ ^ 2) = ∫ v, ‖G v‖ ^ 2 :=
    integral_add_right_eq_self (μ := volume) (fun v => ‖G v‖ ^ 2) a
  unfold defect
  calc ∫ v, ‖G (v + a) - G v‖ ^ 2 ≤ ∫ v, (2 * ‖G (v + a)‖ ^ 2 + 2 * ‖G v‖ ^ 2) :=
        integral_mono i1 ((iA.const_mul 2).add (iB.const_mul 2)) hpt
    _ = 4 * E G := by
      rw [integral_add (iA.const_mul 2) (iB.const_mul 2), integral_const_mul, integral_const_mul,
        htr]
      unfold E; ring

lemma continuous_ac (g : WeilCompactSmoothGV1) : Continuous (ac (logLift g.1)) := by
  have hA : Continuous (WeilAutocorrelationV1 g) :=
    (WeilAutocorrelationCompactSmoothV1 g).2.1.continuous
  have h : ac (logLift g.1) = fun u => ((exp (u / 2) : ℝ) : ℂ) * WeilAutocorrelationV1 g (exp u) := by
    funext u
    rw [ac_eq_logCorrelation, logCorrelation_eq_autocorrelation_v25]
  rw [h]
  have h1 : Continuous (fun u : ℝ => ((exp (u / 2) : ℝ) : ℂ)) := by fun_prop
  exact h1.mul (hA.comp continuous_exp)

lemma continuous_defect (g : WeilCompactSmoothGV1) : Continuous (defect (logLift g.1)) := by
  have h : defect (logLift g.1) = fun u => 2 * (energy g.1 - (ac (logLift g.1) u).re) := by
    funext u; linarith [re_ac g u]
  rw [h]
  exact continuous_const.mul (continuous_const.sub (Complex.continuous_re.comp (continuous_ac g)))

theorem integrableOn_defect_div (g : WeilCompactSmoothGV1) :
    IntegrableOn (fun h => defect (logLift g.1) h / h) (Ioc 0 1) := by
  have hk : IntegrableOn (fun w => 4 * (κ w * defect (logLift g.1) w)) (Ioc 0 1) :=
    ((integrableOn_kappa_defect g).mono_set Ioc_subset_Ioi_self).const_mul 4
  have hm : AEStronglyMeasurable (fun h => defect (logLift g.1) h / h)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact ((continuous_defect g).continuousOn).div continuousOn_id
      (fun h hh => (ne_of_gt hh.1))
  refine Integrable.mono' hk hm ((ae_restrict_iff' measurableSet_Ioc).mpr
    (Eventually.of_forall fun h hh => ?_))
  have hd := defect_nonneg (logLift g.1) h
  have hpos : 0 < h := hh.1
  rw [Real.norm_of_nonneg (div_nonneg hd hpos.le)]
  have hκ := kappa_ge_inner hpos hh.2
  have e : defect (logLift g.1) h / h = 4 * (1 / (4 * h) * defect (logLift g.1) h) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ hd) (by norm_num)

lemma integral_exp_half_Ioi_one : ∫ w in Ioi (1 : ℝ), exp (-(w / 2)) = 2 * exp (-(1 / 2)) := by
  have hd : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt (fun y => -2 * exp (-(y / 2))) (exp (-(x / 2))) x := by
    intro x _
    have := (((hasDerivAt_id' x).div_const 2).neg.exp).const_mul (-2)
    refine this.congr_deriv ?_
    show -2 * (exp (-(x / 2)) * -(1 / 2)) = exp (-(x / 2))
    ring
  have hc : ContinuousWithinAt (fun y : ℝ => -2 * exp (-(y / 2))) (Ici 1) 1 :=
    (by fun_prop : Continuous fun y : ℝ => -2 * exp (-(y / 2))).continuousWithinAt
  have hlim : Tendsto (fun y : ℝ => -2 * exp (-(y / 2))) atTop (𝓝 0) := by
    have e2 : Tendsto (fun u : ℝ => exp (-(u / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    simpa using e2.const_mul (-2)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd (fun x _ => (exp_pos _).le) hlim]
  ring

theorem archE_le (g : WeilCompactSmoothGV1) :
    archE (logLift g.1) ≤ 3 / 2 * D1 (logLift g.1) + 12 * E (logLift g.1) := by
  set G := logLift g.1 with hGdef
  have hfull := integrableOn_kappa_defect g
  have hinner : IntegrableOn (fun w => κ w * defect G w) (Ioc 0 1) :=
    hfull.mono_set Ioc_subset_Ioi_self
  have htail : IntegrableOn (fun w => κ w * defect G w) (Ioi 1) :=
    hfull.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsplit : archE G = (∫ w in Ioc (0 : ℝ) 1, κ w * defect G w) +
      ∫ w in Ioi (1 : ℝ), κ w * defect G w := by
    unfold archE
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hinner htail]
  have hD := integrableOn_defect_div g
  have h1 : (∫ w in Ioc (0 : ℝ) 1, κ w * defect G w) ≤
      ∫ w in Ioc (0 : ℝ) 1, 3 / 2 * (defect G w / w) := by
    refine setIntegral_mono_on hinner (hD.const_mul _) measurableSet_Ioc ?_
    intro w hw
    have hd := defect_nonneg G w
    have hk := kappa_le_inner hw.1 hw.2
    have e : 3 / 2 * (defect G w / w) = 3 / 2 / w * defect G w := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hk hd
  have hE := defect_le (logLift_continuous g) (logLift_hasCompactSupport g)
  have hexp : IntegrableOn (fun w : ℝ => exp (-(w / 2))) (Ioi 1) := by
    have hd : ∀ x ∈ Ioi (1 : ℝ),
        HasDerivAt (fun y => -2 * exp (-(y / 2))) (exp (-(x / 2))) x := by
      intro x _
      have := (((hasDerivAt_id' x).div_const 2).neg.exp).const_mul (-2)
      refine this.congr_deriv ?_
      show -2 * (exp (-(x / 2)) * -(1 / 2)) = exp (-(x / 2))
      ring
    have hc : ContinuousWithinAt (fun y : ℝ => -2 * exp (-(y / 2))) (Ici 1) 1 :=
      (by fun_prop : Continuous fun y : ℝ => -2 * exp (-(y / 2))).continuousWithinAt
    have hlim : Tendsto (fun y : ℝ => -2 * exp (-(y / 2))) atTop (𝓝 0) := by
      have e2 : Tendsto (fun u : ℝ => exp (-(u / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      simpa using e2.const_mul (-2)
    exact integrableOn_Ioi_deriv_of_nonneg hc hd (fun x _ => (exp_pos _).le) hlim
  have h2 : (∫ w in Ioi (1 : ℝ), κ w * defect G w) ≤
      ∫ w in Ioi (1 : ℝ), 6 * E G * exp (-(w / 2)) := by
    refine setIntegral_mono_on htail (hexp.const_mul _) measurableSet_Ioi ?_
    intro w hw
    have hw1 : (1 : ℝ) ≤ w := le_of_lt hw
    have hk := kappa_le_tail hw1
    have hk0 := kappa_nonneg (lt_of_lt_of_le zero_lt_one hw1)
    have hd := defect_nonneg G w
    have := mul_le_mul hk (hE w) hd (by positivity)
    nlinarith [exp_pos (-(w / 2))]
  have h3 : (∫ w in Ioi (1 : ℝ), 6 * E G * exp (-(w / 2))) ≤ 12 * E G := by
    rw [integral_const_mul, integral_exp_half_Ioi_one]
    have : exp (-(1 / 2 : ℝ)) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    have hE0 := E_nonneg G
    nlinarith
  have h4 : (∫ w in Ioc (0 : ℝ) 1, 3 / 2 * (defect G w / w)) = 3 / 2 * D1 G := by
    rw [integral_const_mul]; rfl
  linarith

lemma archE_nonneg (G : ℝ → ℂ) : 0 ≤ archE G := by
  unfold archE
  refine setIntegral_nonneg measurableSet_Ioi fun w hw => ?_
  exact mul_nonneg (kappa_nonneg hw) (defect_nonneg G w)

lemma D1_nonneg (G : ℝ → ℂ) : 0 ≤ D1 G := by
  unfold D1
  refine setIntegral_nonneg measurableSet_Ioc fun w hw => ?_
  exact div_nonneg (defect_nonneg G w) hw.1.le

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  have := ArithmeticFunction.vonMangoldt_nonneg (n := n + 1)
  positivity

lemma c1_nonneg : 0 ≤ c1 := by
  unfold c1
  have h1 : 0 ≤ log (8 * π) := Real.log_nonneg (by nlinarith [pi_gt_three])
  have h2 := one_half_lt_eulerMascheroniConstant
  have h3 := pi_pos
  linarith

theorem abs_primeL_le (g : WeilCompactSmoothGV1) (L : ℝ) :
    |primeL L (logLift g.1)| ≤ SL L * E (logLift g.1) := by
  unfold primeL SL
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_of_nonneg (wt_nonneg n), E_logLift]
  refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg n)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [ac_eq_logCorrelation]
  exact norm_logCorrelation_le_energy_v25 g _

/-- R5b. `|Q L G| ≤ CL L · N2 G` for `G = logLift g`. -/
theorem Q_abs_le (g : WeilCompactSmoothGV1) (L : ℝ) :
    |Q L (logLift g.1)| ≤ CL L * N2 (logLift g.1) := by
  set G := logLift g.1
  have hA := archE_le g
  have hA0 := archE_nonneg G
  have hP := abs_primeL_le g L
  have hE := E_nonneg G
  have hD := D1_nonneg G
  have hc := c1_nonneg
  have hS : 0 ≤ SL L := Finset.sum_nonneg fun n _ => wt_nonneg n
  have hP' := abs_le.mp (hP.trans le_rfl)
  have k1 : 3 / 2 * D1 G ≤ (12 + c1 + SL L) * D1 G :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  have k2 : 0 ≤ c1 * E G := mul_nonneg hc hE
  have k3 : 0 ≤ SL L * E G := mul_nonneg hS hE
  unfold Q CL N2
  rw [abs_le]
  constructor <;> nlinarith

lemma sq_le_mul_of_forall {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → x ≤ t / 2 * A + 1 / (2 * t) * B) : x ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · rw [← hx0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg hA hB
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · exfalso
    have ht : 0 < (B + 1) / x := by positivity
    have h1 := h _ ht
    rw [← hA0, mul_zero, zero_add] at h1
    have e : 1 / (2 * ((B + 1) / x)) * B = x * (B / (2 * (B + 1))) := by
      have : B + 1 ≠ 0 := by positivity
      field_simp
    have h2 : B / (2 * (B + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    rw [e] at h1
    nlinarith
  · have ht : 0 < x / A := by positivity
    have h1 := h _ ht
    have e : x / A / 2 * A + 1 / (2 * (x / A)) * B = x / 2 + A * B / (2 * x) := by
      field_simp
    rw [e] at h1
    have h2 : x / 2 ≤ A * B / (2 * x) := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith

/-- R5c. The autocorrelation at `u` is bounded by the masses of `G` at the two window edges. -/
theorem norm_ac_sq_le {G : ℝ → ℂ} (hG : Continuous G) (hc : HasCompactSupport G) {L u : ℝ}
    (hs : Function.support G ⊆ Icc (-L) L) (hu : u ≤ 2 * L) :
    ‖ac G u‖ ^ 2 ≤ (∫ v in (u - L)..L, ‖G v‖ ^ 2) * ∫ v in (-L)..(L - u), ‖G v‖ ^ 2 := by
  set S := Icc (-L) (L - u)
  have hle : -L ≤ L - u := by linarith
  have hS : ac G u = ∫ v in S, G (v + u) * star (G v) := by
    unfold ac
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    simp only [S, mem_Icc, not_and_or, not_le] at hv
    rcases hv with hv | hv
    · have : G v = 0 := by
        by_contra h0
        have := hs h0
        simp only [mem_Icc] at this
        linarith [this.1]
      rw [this, star_zero, mul_zero]
    · have : G (v + u) = 0 := by
        by_contra h0
        have := hs h0
        simp only [mem_Icc] at this
        linarith [this.2]
      rw [this, zero_mul]
  have ip : IntegrableOn (fun v => ‖G (v + u)‖ * ‖G v‖) S := by
    have := (integrable_prod hG hc u).norm.integrableOn (s := S)
    refine this.congr_fun (fun v _ => ?_) measurableSet_Icc
    simp only [norm_mul, norm_star]
  have i1 : IntegrableOn (fun v => ‖G (v + u)‖ ^ 2) S :=
    (integrable_sq (translate_cs hG hc u).1 (translate_cs hG hc u).2).integrableOn
  have i2 : IntegrableOn (fun v => ‖G v‖ ^ 2) S := (integrable_sq hG hc).integrableOn
  set A := ∫ v in S, ‖G (v + u)‖ ^ 2
  set B := ∫ v in S, ‖G v‖ ^ 2
  set x := ∫ v in S, ‖G (v + u)‖ * ‖G v‖
  have hnorm : ‖ac G u‖ ≤ x := by
    rw [hS]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext v; simp only [norm_mul, norm_star]
  have hx0 : 0 ≤ x := setIntegral_nonneg measurableSet_Icc fun v _ => by positivity
  have hA0 : 0 ≤ A := setIntegral_nonneg measurableSet_Icc fun v _ => by positivity
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Icc fun v _ => by positivity
  have hxAB : x ^ 2 ≤ A * B := by
    refine sq_le_mul_of_forall hx0 hA0 hB0 fun t ht => ?_
    have i3 : IntegrableOn (fun v => t / 2 * ‖G (v + u)‖ ^ 2 + 1 / (2 * t) * ‖G v‖ ^ 2) S := by
      have := (i1.const_mul (t / 2)).add (i2.const_mul (1 / (2 * t)))
      exact this.congr (Eventually.of_forall fun v => rfl)
    calc x ≤ ∫ v in S, (t / 2 * ‖G (v + u)‖ ^ 2 + 1 / (2 * t) * ‖G v‖ ^ 2) :=
          setIntegral_mono_on ip i3 measurableSet_Icc fun v _ => mul_le_half ht
      _ = t / 2 * A + 1 / (2 * t) * B := by
          rw [integral_add (i1.const_mul (t / 2)) (i2.const_mul (1 / (2 * t))),
            integral_const_mul, integral_const_mul]
  have hAeq : A = ∫ v in (u - L)..L, ‖G v‖ ^ 2 := by
    have h1 : A = ∫ v in (-L)..(L - u), ‖G (v + u)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hle]
      exact integral_Icc_eq_integral_Ioc
    rw [h1, intervalIntegral.integral_comp_add_right (fun v => ‖G v‖ ^ 2) u,
      show -L + u = u - L by ring, show L - u + u = L by ring]
  have hBeq : B = ∫ v in (-L)..(L - u), ‖G v‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hle]
    exact integral_Icc_eq_integral_Ioc
  have hn0 : 0 ≤ ‖ac G u‖ := norm_nonneg _
  rw [← hAeq, ← hBeq]
  nlinarith

/-- R5c for the repository tests: `logCorrelationV25 g u` at the window edge. -/
theorem norm_logCorrelation_sq_le (g : WeilCompactSmoothGV1) {L u : ℝ}
    (hw : LogWindowContainsV1 g L) (hu : u ≤ 2 * L) :
    ‖logCorrelationV25 g u‖ ^ 2 ≤
      (∫ v in (u - L)..L, ‖logLift g.1 v‖ ^ 2) * ∫ v in (-L)..(L - u), ‖logLift g.1 v‖ ^ 2 := by
  rw [← ac_eq_logCorrelation]
  exact norm_ac_sq_le (logLift_continuous g) (logLift_hasCompactSupport g)
    ((subset_tsupport _).trans hw) hu

end AEGIS.ExplicitBoundV1

#print axioms AEGIS.ExplicitBoundV1.explicit_window
#print axioms AEGIS.ExplicitBoundV1.Q_abs_le
#print axioms AEGIS.ExplicitBoundV1.norm_ac_sq_le
#print axioms AEGIS.ExplicitBoundV1.norm_logCorrelation_sq_le
