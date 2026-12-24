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

import ArchDilationV1
import WeilWidthArchIntegralV27
import WeilAutocorrelationRealityV1

/-!
# Lemma R, step R5a: the explicit side of an autocorrelation in log coordinates

For `g : WeilCompactSmoothGV1` with `G = logLift g` (`G v = e^{v/2} g (e^v)`), `ac G u` is the
repository `logCorrelationV25 g u`, and

* `re_ac`: `Re ac G u = energy g - defect G u / 2`;
* `primeTerm_re`: `Re WeilPrimeTermV1 (WeilAutocorrelationV1 g) n = 2 Λ(m) m^{-1/2} Re ac G (log m)`,
  `m = n + 1`;
* `arch_integrand_eq`: for `u > 0` the repository log integrand `widthArchLogIntegrandV26 g u`
  equals `energy g · k0 u - κ u · defect G u`, `k0 u = 2 e^u / ((e^{u/2} + 1)(e^u + 1))`;
* `integrableOn_kappa_defect`: `κ · defect G` is integrable on `(0, ∞)`;
* `explicit_re_eq`: `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) =
  Re WeilPrimeSumV1 (WeilAutocorrelationV1 g) + (log 4π + γ + ∫_{u>0} k0) · energy g - archE G`.

No moment condition and no window is assumed.
-/

open MeasureTheory Set Real
open scoped ComplexConjugate

namespace AEGIS.ExplicitLogV1

open AEGIS.AveragedTranslationV1 AEGIS.ArchDilationV1
open AEGIS.WeilDisjointEnergyV2 AEGIS.WeilLogCoordinateIsometryV21
open AEGIS.WeilWidthArchCorrelationV25 AEGIS.WeilWidthArchBudgetV26
open AEGIS.WeilWidthArchIntegralV27

/-- The archimedean kernel of `energy`, `(e^{u/2} - 1) / sinh u` for `u > 0`. -/
noncomputable def k0 (u : ℝ) : ℝ := 2 * exp u / ((exp (u / 2) + 1) * (exp u + 1))

theorem ac_eq_logCorrelation (g : WeilCompactSmoothGV1) (u : ℝ) :
    ac (logLift g.1) u = logCorrelationV25 g u := rfl

theorem ac_zero (g : WeilCompactSmoothGV1) : ac (logLift g.1) 0 = (energy g.1 : ℂ) := by
  have h1 : (fun v => logLift g.1 (v + 0) * star (logLift g.1 v)) =
      fun v => ((‖logLift g.1 (v + 0)‖ ^ 2 : ℝ) : ℂ) := by
    funext v
    rw [add_zero, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold ac
  rw [h1, integral_complex_ofReal, shifted_logLift_sq_integral_v25 g 0]

lemma norm_sub_sq (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_sub, Complex.star_def]

theorem re_ac (g : WeilCompactSmoothGV1) (u : ℝ) :
    (ac (logLift g.1) u).re = energy g.1 - defect (logLift g.1) u / 2 := by
  have i1 := shifted_logLift_sq_integrable_v25 g u
  have i2 := logLift_sq_integrable_v25 g
  have i3 : Integrable (fun v => (logLift g.1 (v + u) * star (logLift g.1 v)).re) :=
    (logCorrelation_integrable_v25 g u).re
  have i12 : Integrable (fun v => ‖logLift g.1 (v + u)‖ ^ 2 + ‖logLift g.1 v‖ ^ 2) := i1.add i2
  have hre : (∫ v, (logLift g.1 (v + u) * star (logLift g.1 v)).re) = (ac (logLift g.1) u).re :=
    integral_re (logCorrelation_integrable_v25 g u)
  have h0 : (∫ v, ‖logLift g.1 v‖ ^ 2) = energy g.1 := by
    simpa using shifted_logLift_sq_integral_v25 g 0
  have hd : defect (logLift g.1) u = energy g.1 + energy g.1 - 2 * (ac (logLift g.1) u).re := by
    unfold defect
    simp_rw [norm_sub_sq]
    rw [integral_sub i12 (i3.const_mul 2), integral_add i1 i2, integral_const_mul,
      shifted_logLift_sq_integral_v25 g u, h0, hre]
  linarith

/-- `Re (A(m) + (1/m) A(1/m)) = 2 m^{-1/2} Re ac G (log m)`, through `A(1/x) = x · conj A(x)`. -/
theorem primeTerm_re (g : WeilCompactSmoothGV1) (n : ℕ) :
    (WeilPrimeTermV1 (WeilAutocorrelationV1 g) n).re =
      2 * (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) *
        (exp (-(log ((n + 1 : ℕ) : ℝ)) / 2) * (ac (logLift g.1) (log ((n + 1 : ℕ) : ℝ))).re) := by
  set x : ℝ := ((n + 1 : ℕ) : ℝ) with hxdef
  have hx : 0 < x := by positivity
  have hrec := weil_autocorrelation_reciprocal_v1 g hx
  have hA : WeilAutocorrelationV1 g x =
      ((exp (-(log x) / 2) : ℝ) : ℂ) * ac (logLift g.1) (log x) := by
    have h := logCorrelation_eq_autocorrelation_v25 g (log x)
    rw [exp_log hx] at h
    rw [ac_eq_logCorrelation, h, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add,
      show -(log x) / 2 + log x / 2 = 0 by ring, exp_zero, Complex.ofReal_one, one_mul]
  have hm : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have key : (1 / ((n + 1 : ℕ) : ℂ)) * ((x : ℂ) * conj (WeilAutocorrelationV1 g x)) =
      conj (WeilAutocorrelationV1 g x) := by
    rw [hxdef, Complex.ofReal_natCast]; field_simp
  dsimp only [WeilPrimeTermV1]
  rw [hrec, key, Complex.re_ofReal_mul, Complex.add_re, Complex.conj_re, hA, Complex.re_ofReal_mul]
  ring

/-- `κ w = e^{w/2} / (e^w - e^{-w})`. -/
lemma kappa_eq (u : ℝ) : κ u = exp (u / 2) / (exp u - exp (-u)) := by
  have h1 : exp u - exp (-u) = exp u * (1 - exp (-(2 * u))) := by
    rw [mul_sub, mul_one, ← exp_add]; ring_nf
  have h2 : exp (u / 2) = exp u * exp (-(u / 2)) := by
    rw [← exp_add]; ring_nf
  rw [κ, h1, h2, mul_div_mul_left _ _ (exp_pos u).ne']

lemma k0_nonneg (u : ℝ) : 0 ≤ k0 u := by unfold k0; positivity

lemma continuous_k0 : Continuous k0 := by
  unfold k0
  exact Continuous.div (by fun_prop) (by fun_prop) (fun u => by positivity)

lemma k0_le (u : ℝ) : k0 u ≤ 2 * exp (-(1 / 2) * u) := by
  unfold k0
  rw [div_le_iff₀ (by positivity)]
  have h1 : exp (-(1 / 2) * u) * exp (u / 2) = 1 := by
    rw [← exp_add, show -(1 / 2) * u + u / 2 = 0 by ring, exp_zero]
  have h2 : 2 * exp (-(1 / 2) * u) * ((exp (u / 2) + 1) * (exp u + 1)) =
      2 * (exp u + 1 + exp (-(1 / 2) * u) * exp u + exp (-(1 / 2) * u)) := by
    have h3 : 2 * exp (-(1 / 2) * u) * ((exp (u / 2) + 1) * (exp u + 1)) =
        2 * ((exp (-(1 / 2) * u) * exp (u / 2)) * exp u + exp (-(1 / 2) * u) * exp (u / 2) +
          exp (-(1 / 2) * u) * exp u + exp (-(1 / 2) * u)) := by ring
    rw [h3, h1]; ring
  rw [h2]
  have p1 := exp_pos (-(1 / 2) * u)
  have p2 := mul_pos p1 (exp_pos u)
  linarith

theorem integrableOn_k0 : IntegrableOn k0 (Ioi 0) := by
  have hb : IntegrableOn (fun u : ℝ => 2 * exp (-(1 / 2) * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  refine Integrable.mono' hb continuous_k0.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (k0_nonneg u)]
  exact k0_le u

lemma k0_eq {u : ℝ} (hu : 0 < u) : k0 u = (exp (u / 2) - 1) / sinh u := by
  have e1 : exp u = exp (u / 2) * exp (u / 2) := by rw [← exp_add]; ring_nf
  have e2 : exp (-u) = (exp (u / 2) * exp (u / 2))⁻¹ := by rw [← e1, exp_neg]
  have ht : 1 < exp (u / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  set t := exp (u / 2) with htdef
  have ht0 : t ≠ 0 := by positivity
  have ht1 : t + 1 ≠ 0 := by positivity
  have ht2 : t * t + 1 ≠ 0 := by positivity
  have hs : sinh u = (t * t * (t * t) - 1) / (2 * (t * t)) := by
    rw [Real.sinh_eq, e2, e1]; field_simp
  have htt : 1 < t * t := by nlinarith
  have hq : t * t * (t * t) - 1 ≠ 0 := by
    have h4 : 1 < t * t * (t * t) := by nlinarith
    exact (sub_pos.mpr h4).ne'
  have hsne : sinh u ≠ 0 := by rw [hs]; exact div_ne_zero hq (by positivity)
  unfold k0
  rw [e1, eq_div_iff hsne, hs]
  field_simp
  ring

/-- The repository log integrand of the archimedean term, in terms of `energy`, `κ` and `defect`. -/
theorem arch_integrand_eq (g : WeilCompactSmoothGV1) {u : ℝ} (hu : 0 < u) :
    widthArchLogIntegrandV26 g u = energy g.1 * k0 u - κ u * defect (logLift g.1) u := by
  have hA : WeilAutocorrelationV1 g (exp u) = ((exp (-u / 2) : ℝ) : ℂ) * ac (logLift g.1) u := by
    have h := logCorrelation_eq_autocorrelation_v25 g u
    rw [ac_eq_logCorrelation, h, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add,
      show -u / 2 + u / 2 = 0 by ring, exp_zero, Complex.ofReal_one, one_mul]
  have e3 : exp u * exp (-u / 2) = exp (u / 2) := by rw [← exp_add]; ring_nf
  have hden : exp u - exp (-u) ≠ 0 := by
    have : exp (-u) < exp u := exp_lt_exp.mpr (by linarith)
    linarith
  unfold widthArchLogIntegrandV26
  rw [hA, Complex.re_ofReal_mul, re_ac, k0_eq hu, kappa_eq, ← mul_assoc, e3, Real.sinh_eq]
  field_simp
  ring

theorem integrableOn_kappa_defect (g : WeilCompactSmoothGV1) :
    IntegrableOn (fun w => κ w * defect (logLift g.1) w) (Ioi 0) := by
  have h1 : IntegrableOn (fun u => energy g.1 * k0 u - widthArchLogIntegrandV26 g u) (Ioi 0) :=
    (integrableOn_k0.const_mul (energy g.1)).sub (width_arch_log_integrableOn_v27 g)
  refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
  dsimp only
  rw [arch_integrand_eq g hu]; ring

theorem arch_re_eq (g : WeilCompactSmoothGV1) :
    (WeilArchimedeanIntegralV1 (WeilAutocorrelationV1 g)).re =
      energy g.1 * (∫ u in Ioi (0 : ℝ), k0 u) - archE (logLift g.1) := by
  rw [archimedean_real_eq_log_integral_v27]
  have h : (∫ u in Ioi (0 : ℝ), widthArchLogIntegrandV26 g u) =
      ∫ u in Ioi (0 : ℝ), (energy g.1 * k0 u - κ u * defect (logLift g.1) u) :=
    setIntegral_congr_fun measurableSet_Ioi (fun u hu => arch_integrand_eq g hu)
  rw [h, integral_sub (integrableOn_k0.const_mul _) (integrableOn_kappa_defect g),
    integral_const_mul]
  rfl

theorem autocorrelation_one (g : WeilCompactSmoothGV1) :
    WeilAutocorrelationV1 g 1 = (energy g.1 : ℂ) := by
  have h := logCorrelation_eq_autocorrelation_v25 g 0
  simp only [zero_div, exp_zero, Complex.ofReal_one, one_mul] at h
  rw [← h, ← ac_eq_logCorrelation, ac_zero]

/-- A primitive of `k0`. -/
noncomputable def F0 (x : ℝ) : ℝ :=
  log (1 + exp (-x)) - 2 * log (1 + exp (-(x / 2))) + 2 * arctan (exp (x / 2))

lemma hasDerivAt_F0 (x : ℝ) : HasDerivAt F0 (k0 x) x := by
  have ha : HasDerivAt (fun y => 1 + exp (-y)) (exp (-x) * -1) x :=
    ((hasDerivAt_neg x).exp).const_add 1
  have hb : HasDerivAt (fun y => 1 + exp (-(y / 2))) (exp (-(x / 2)) * -(1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).neg.exp.const_add 1
  have hc : HasDerivAt (fun y => exp (y / 2)) (exp (x / 2) * (1 / 2)) x :=
    ((hasDerivAt_id' x).div_const 2).exp
  have hF := ((ha.log (by positivity)).sub ((hb.log (by positivity)).const_mul 2)).add
    (hc.arctan.const_mul 2)
  unfold F0
  refine hF.congr_deriv ?_
  have e1 : exp x = exp (x / 2) * exp (x / 2) := by rw [← exp_add]; ring_nf
  have e2 : exp (-x) = (exp (x / 2) * exp (x / 2))⁻¹ := by rw [← e1, exp_neg]
  have e3 : exp (-(x / 2)) = (exp (x / 2))⁻¹ := exp_neg _
  unfold k0
  rw [e2, e3, e1]
  have ht : 0 < exp (x / 2) := exp_pos _
  set t := exp (x / 2)
  have h1 : t + 1 ≠ 0 := by positivity
  have h2 : 1 + t ^ 2 ≠ 0 := by positivity
  have h3 : t * t + 1 ≠ 0 := by positivity
  have h4 : 1 + (t * t)⁻¹ ≠ 0 := by positivity
  have h5 : 1 + t⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- `∫_{u>0} k0 = log 2 + π/2`. -/
theorem integral_k0 : ∫ u in Ioi (0 : ℝ), k0 u = log 2 + π / 2 := by
  have e1 : Filter.Tendsto (fun u : ℝ => exp (-u)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have e2 : Filter.Tendsto (fun u : ℝ => exp (-(u / 2))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have e3 : Filter.Tendsto (fun u : ℝ => exp (u / 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have l1 : Filter.Tendsto (fun u => log (1 + exp (-u))) Filter.atTop (nhds (log (1 + 0))) :=
    (tendsto_const_nhds.add e1).log (by norm_num)
  have l2 : Filter.Tendsto (fun u => log (1 + exp (-(u / 2)))) Filter.atTop
      (nhds (log (1 + 0))) :=
    (tendsto_const_nhds.add e2).log (by norm_num)
  have l3 : Filter.Tendsto (fun u => arctan (exp (u / 2))) Filter.atTop (nhds (π / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp e3
  have hlim : Filter.Tendsto F0 Filter.atTop (nhds π) := by
    have h := (l1.sub (l2.const_mul 2)).add (l3.const_mul 2)
    have hv : log (1 + 0) - 2 * log (1 + 0) + 2 * (π / 2) = π := by
      rw [add_zero, log_one]; ring
    rw [hv] at h
    exact h
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hasDerivAt_F0 0).continuousAt.continuousWithinAt
    (fun x _ => hasDerivAt_F0 x) integrableOn_k0 hlim]
  have h0 : F0 0 = -log 2 + π / 2 := by
    unfold F0
    rw [neg_zero, zero_div, neg_zero, exp_zero, arctan_one, show (1 : ℝ) + 1 = 2 by norm_num]
    ring
  rw [h0]; ring

/-- R5a. The explicit side of the autocorrelation of `g`, in log coordinates. -/
theorem explicit_re_eq (g : WeilCompactSmoothGV1) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re +
        (log (4 * π) + eulerMascheroniConstant + ∫ u in Ioi (0 : ℝ), k0 u) * energy g.1 -
          archE (logLift g.1) := by
  unfold WeilExplicitRightSideV1 WeilArchimedeanConstantV1
  rw [Complex.add_re, Complex.add_re, arch_re_eq, autocorrelation_one, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  ring

/-- R5a with the constant evaluated: `log 4π + γ + log 2 + π/2 = log 8π + γ + π/2`. -/
theorem explicit_re_eq' (g : WeilCompactSmoothGV1) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re +
        (log (8 * π) + eulerMascheroniConstant + π / 2) * energy g.1 - archE (logLift g.1) := by
  have hl : log (8 * π) = log (4 * π) + log 2 := by
    rw [show (8 : ℝ) * π = 4 * π * 2 by ring]
    exact log_mul (by positivity) (by norm_num)
  rw [explicit_re_eq, integral_k0, hl]
  ring

end AEGIS.ExplicitLogV1

#print axioms AEGIS.ExplicitLogV1.re_ac
#print axioms AEGIS.ExplicitLogV1.primeTerm_re
#print axioms AEGIS.ExplicitLogV1.arch_integrand_eq
#print axioms AEGIS.ExplicitLogV1.integrableOn_kappa_defect
#print axioms AEGIS.ExplicitLogV1.explicit_re_eq
#print axioms AEGIS.ExplicitLogV1.integral_k0
#print axioms AEGIS.ExplicitLogV1.explicit_re_eq'
