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

import ArchBoundV1

open MeasureTheory Set Complex Filter Topology

namespace AEGIS.ExplicitContinuityV1
open AEGIS.LeftClosedV1

/-- Prime terms vanish once both `m` and `1/m` leave the support window. -/
lemma primeTerm_eq_zero {h : ℝ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hhi : ∀ x, R < x → h x = 0) (hlo : ∀ x, 0 < x → x < R⁻¹ → h x = 0)
    {n : ℕ} (hn : ⌈R⌉₊ ≤ n) : WeilPrimeTermV1 h n = 0 := by
  have hm : R < ((n + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil R; push_cast
    have : (⌈R⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := hhi _ hm
  have h2 := hlo (((n + 1 : ℕ) : ℝ))⁻¹ (inv_pos.mpr hm0)
    (inv_strictAnti₀ (by linarith) hm)
  simp only [WeilPrimeTermV1]
  rw [h1, h2]; simp

lemma primeSum_eq_finset {h : ℝ → ℂ} {R : ℝ} (hR : 1 ≤ R)
    (hhi : ∀ x, R < x → h x = 0) (hlo : ∀ x, 0 < x → x < R⁻¹ → h x = 0) :
    WeilPrimeSumV1 h = ∑ n ∈ Finset.range ⌈R⌉₊, WeilPrimeTermV1 h n := by
  unfold WeilPrimeSumV1
  apply tsum_eq_sum
  intro n hn
  exact primeTerm_eq_zero hR hhi hlo (by simpa using hn)

lemma tendsto_primeTerm {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ}
    (hpt : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (F x))) (n : ℕ) :
    Tendsto (fun k => WeilPrimeTermV1 (f k) n) atTop (𝓝 (WeilPrimeTermV1 F n)) := by
  simp only [WeilPrimeTermV1]
  exact ((hpt _).add ((hpt _).const_mul _)).const_mul _

lemma rpow_bound {x R : ℝ} (hR : 1 ≤ R) (hx : 1 < x) (hxR : x ≤ R) (c : ℝ) (hc : 0 ≤ c) :
    c ≤ c * R ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hx2 : 0 < x ^ 2 := by positivity
  rw [mul_assoc, ← div_eq_mul_inv]
  have : 1 ≤ R ^ 2 / x ^ 2 := by
    rw [le_div_iff₀ hx2, one_mul]; nlinarith
  nlinarith

lemma far_rpow {x S : ℝ} (hS : 0 ≤ S) (hx : 2 ≤ x) :
    3 * S / ((x - 1) * (x + 1)) ≤ 4 * S * x ^ (-2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_neg hx0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hp : 0 < (x - 1) * (x + 1) := by nlinarith
  rw [div_le_iff₀ hp, mul_assoc, mul_comm (x ^ 2)⁻¹, ← mul_assoc, mul_assoc (4*S)]
  have hx2 : 0 < x ^ 2 := by positivity
  have : (x - 1) * (x + 1) * (x ^ 2)⁻¹ ≥ 3 / 4 := by
    rw [ge_iff_le, ← div_eq_mul_inv, le_div_iff₀ hx2]; nlinarith
  nlinarith

/-- Continuity of the explicit side along a sequence with a common support window,
a common sup bound, a common Lipschitz constant and pointwise convergence. -/
theorem tendsto_explicitRightSide {f : ℕ → ℝ → ℂ} {F : ℝ → ℂ} {R S K : ℝ}
    (hR : 2 ≤ R) (hcont : ∀ k, Continuous (f k))
    (hhi : ∀ k x, R < x → f k x = 0) (hlo : ∀ k x, 0 < x → x < R⁻¹ → f k x = 0)
    (hS : ∀ k x, ‖f k x‖ ≤ S) (hK : ∀ k x y, ‖f k x - f k y‖ ≤ K * |x - y|)
    (hpt : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (F x))) :
    Tendsto (fun k => WeilExplicitRightSideV1 (f k)) atTop (𝓝 (WeilExplicitRightSideV1 F)) := by
  have hR1 : (1 : ℝ) ≤ R := by linarith
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0 0)
  have hK0 : 0 ≤ K := by
    have := hK 0 1 0; simp at this; exact le_trans (norm_nonneg _) (by simpa using this)
  have hFhi : ∀ x, R < x → F x = 0 := fun x hx =>
    tendsto_nhds_unique (hpt x) (by simp [hhi _ x hx])
  have hFlo : ∀ x, 0 < x → x < R⁻¹ → F x = 0 := fun x h0 hx =>
    tendsto_nhds_unique (hpt x) (by simp [hlo _ x h0 hx])
  -- prime part
  have hprime : Tendsto (fun k => WeilPrimeSumV1 (f k)) atTop (𝓝 (WeilPrimeSumV1 F)) := by
    simp only [primeSum_eq_finset hR1 (hhi _) (hlo _), primeSum_eq_finset hR1 hFhi hFlo]
    exact tendsto_finsetSum _ fun n _ => tendsto_primeTerm hpt n
  -- archimedean part
  set C : ℝ := (2 * K + S) * R ^ 2 + 4 * S
  have harch : Tendsto (fun k => WeilArchimedeanIntegralV1 (f k)) atTop
      (𝓝 (WeilArchimedeanIntegralV1 F)) := by
    unfold WeilArchimedeanIntegralV1
    refine tendsto_integral_of_dominated_convergence (fun x => C * x ^ (-2 : ℝ)) ?_ ?_ ?_ ?_
    · intro k
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      have hx1 : (1 : ℝ) < x := hx
      have hx0 : x ≠ 0 := by linarith
      unfold WeilArchimedeanIntegrandV1
      apply ContinuousAt.continuousWithinAt
      apply ContinuousAt.div
      · refine ((hcont k).continuousAt.add ?_).sub ?_
        · exact (continuousAt_const.div (Complex.continuous_ofReal.continuousAt)
          (by exact_mod_cast hx0)).mul ((hcont k).continuousAt.comp (continuousAt_inv₀ hx0))
        · exact (continuousAt_const.div (Complex.continuous_ofReal.continuousAt)
            (by exact_mod_cast hx0)).mul continuousAt_const
      · exact Complex.continuous_ofReal.continuousAt.sub
          (Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hx0))
      · rw [den_eq hx1]
        have : 0 < (x - 1) * (x + 1) / x := by
          have : 0 < x := by linarith
          have : 0 < x - 1 := by linarith
          positivity
        exact_mod_cast this.ne'
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul C
    · intro k
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
      have hx1 : (1 : ℝ) < x := hx
      rcases le_or_gt x R with hxR | hxR
      · calc _ ≤ 2 * K + S := integrand_bound_near (f k) (hK k) (hS k) hx1
          _ ≤ (2 * K + S) * R ^ 2 * x ^ (-2 : ℝ) := rpow_bound hR1 hx1 hxR _ (by positivity)
          _ ≤ C * x ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simp only [C]; linarith
      · calc _ ≤ 3 * S / ((x - 1) * (x + 1)) :=
            integrand_bound_far (f k) (hS k) (hhi k) hx1 hxR
          _ ≤ 4 * S * x ^ (-2 : ℝ) := far_rpow hS0 (by linarith)
          _ ≤ C * x ^ (-2 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            simp only [C]; nlinarith [sq_nonneg R]
    · refine Eventually.of_forall fun x => ?_
      unfold WeilArchimedeanIntegrandV1
      exact ((((hpt x).add ((hpt _).const_mul _)).sub ((hpt 1).const_mul _))).div_const _
  unfold WeilExplicitRightSideV1
  exact (hprime.add ((hpt 1).const_mul _)).add harch

end AEGIS.ExplicitContinuityV1

#print axioms AEGIS.ExplicitContinuityV1.tendsto_explicitRightSide
