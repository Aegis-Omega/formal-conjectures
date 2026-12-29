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

import MomentKillV1

/-!
# Lemma R, bridge for R4: `mom (±1/2)` are the two Weil moments

For `G = logLift g`, `G v = e^{v/2} g (e^v)` (the body of
`AEGIS.WeilLogCoordinateIsometryV21.logLift`, restated here so the module needs Mathlib and
`MomentKillV1` only):

* `mom_half_logLift`: `mom (1/2) G = ∫_{x > 0} g x`;
* `mom_neg_half_logLift`: `mom (-1/2) G = ∫_{x > 0} g x / x`;
* `weilMoments_iff_mom`: the body of `WeilMomentConditionsV1 g` holds iff both moments of `G`
  vanish.

No hypothesis on `g` is needed: the substitution `x = e^v` holds for the Bochner integral of any
function (both sides are `0` when one of them is not integrable).
-/

open MeasureTheory Set Real

namespace AEGIS.MomentBridgeV1

open AEGIS.MomentKillV1

/-- Same body as `AEGIS.WeilLogCoordinateIsometryV21.logLift`. -/
noncomputable def logLift (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  Complex.ofReal (Real.exp (t / 2)) * g (Real.exp t)

/-- Whole-line substitution `x = e^v` for complex integrands. -/
theorem integral_Ioi_eq_integral_exp (f : ℝ → ℂ) :
    (∫ x in Ioi (0 : ℝ), f x) = ∫ v : ℝ, ((Real.exp v : ℝ) : ℂ) * f (Real.exp v) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul (f := Real.exp) (f' := Real.exp)
    (s := univ) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (injOn_of_injective Real.exp_injective) f
  rw [image_univ, Real.range_exp, Measure.restrict_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [abs_of_pos (Real.exp_pos v), Complex.real_smul]

lemma exp_half_mul_exp_half (v : ℝ) :
    Real.exp (v / 2) * Real.exp (1 / 2 * v) = Real.exp v := by
  rw [← Real.exp_add]; congr 1; ring

lemma exp_half_mul_exp_neg_half (v : ℝ) :
    Real.exp (v / 2) * Real.exp (-(1 / 2) * v) = 1 := by
  rw [← Real.exp_add, show v / 2 + -(1 / 2) * v = 0 by ring, Real.exp_zero]

/-- `mom (1/2) (logLift g) = ∫_{x>0} g x` (the Weil moment `∫ g`). -/
theorem mom_half_logLift (g : ℝ → ℂ) :
    mom (1 / 2) (logLift g) = ∫ x in Ioi (0 : ℝ), g x := by
  rw [integral_Ioi_eq_integral_exp, mom]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [logLift]
  rw [← exp_half_mul_exp_half v]
  push_cast
  ring

/-- `mom (-1/2) (logLift g) = ∫_{x>0} g x / x` (the Weil moment `∫ g / x`). -/
theorem mom_neg_half_logLift (g : ℝ → ℂ) :
    mom (-(1 / 2)) (logLift g) = ∫ x in Ioi (0 : ℝ), g x / (x : ℂ) := by
  rw [integral_Ioi_eq_integral_exp, mom]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [logLift]
  have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  have h1 : ((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(1 / 2) * v) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, exp_half_mul_exp_neg_half, Complex.ofReal_one]
  calc ((Real.exp (v / 2) : ℝ) : ℂ) * g (Real.exp v) * ((Real.exp (-(1 / 2) * v) : ℝ) : ℂ)
      = (((Real.exp (v / 2) : ℝ) : ℂ) * ((Real.exp (-(1 / 2) * v) : ℝ) : ℂ)) * g (Real.exp v) := by
        ring
    _ = ((Real.exp v : ℝ) : ℂ) * (g (Real.exp v) / ((Real.exp v : ℝ) : ℂ)) := by
        rw [h1]; field_simp

/-- The body of `WeilMomentConditionsV1 g` (`∫ g / x = 0 ∧ ∫ g = 0` over `Ioi 0`) is exactly the
vanishing of `mom (-1/2)` and `mom (1/2)` of `logLift g`. -/
theorem weilMoments_iff_mom (g : ℝ → ℂ) :
    ((∫ x in Ioi (0 : ℝ), g x / (x : ℂ)) = 0 ∧ (∫ x in Ioi (0 : ℝ), g x) = 0) ↔
      (mom (-(1 / 2)) (logLift g) = 0 ∧ mom (1 / 2) (logLift g) = 0) := by
  rw [mom_neg_half_logLift, mom_half_logLift]

end AEGIS.MomentBridgeV1

#print axioms AEGIS.MomentBridgeV1.integral_Ioi_eq_integral_exp
#print axioms AEGIS.MomentBridgeV1.mom_half_logLift
#print axioms AEGIS.MomentBridgeV1.mom_neg_half_logLift
#print axioms AEGIS.MomentBridgeV1.weilMoments_iff_mom
