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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisSplitPrimeV1
public import FormalConjecturesUtil.AegisQ20.AegisSplitLimitV1
public import FormalConjecturesUtil.AegisQ20.AegisUniformTailV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A smaller secondary argument in the split construction

Use the exact endpoint allowed by the unconditional tail lemma. One unit of
slack in the logarithm pays for rounding the auxiliary integer down.
-/
namespace AegisOmega.Discrete.Lift
open New New.Data Real Filter
noncomputable section

def secondaryCut (y : ℝ) := exp (√y) + 1
def secondaryPremium (x : ℝ) := exp (12 * splitBudget (log x) + √(log x))

theorem secondary_cut_fits :
    ∀ᶠ y : ℝ in atTop, 2e6 * y ≤ secondaryCut y ∧ secondaryCut y ≤ exp (splitBudget y) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), split_secondary_exponent,
    splitBudget_top.eventually_ge_atTop 1,
    ((Real.tendsto_exp_div_pow_atTop 2).comp Real.tendsto_sqrt_atTop).eventually_ge_atTop 2e6]
    with y hy hh hw hv
  change 2e6 ≤ exp (√y) / (√y)^2 at hv
  rw [Real.sq_sqrt hy.le, le_div_iff₀ hy] at hv
  have he : 1 ≤ exp (splitBudget y) - 1 := by
    linarith only [hw,Real.add_one_le_exp (splitBudget y)]
  have ht := Real.sqrt_le_iff.mpr ⟨Real.log_nonneg he,hh _ le_rfl⟩
  have hu := (Real.le_log_iff_exp_le (zero_lt_one.trans_le he)).mp ht
  unfold secondaryCut
  exact ⟨by linarith only [hv],by linarith only [hu]⟩

theorem secondary_above {C : ℝ} (hc : 4 * √22 < C) :
    ∀ᶠ x : ℝ in atTop, 12 * splitBudget (Real.log x) + √(Real.log x) ≤
      C * √(Real.log x * Real.log (Real.log x)) := by
  obtain ⟨c,hc',hc''⟩ := exists_between hc
  have hp : 0 < C - c := sub_pos.mpr hc''
  filter_upwards [split_above (C := 13*c/12) (by linarith only [hc']),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (1/(C-c)^2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hb ht hx
  change 1/(C-c)^2 ≤ log (log x) at ht
  have hy : 0 ≤ log x := zero_le_one.trans hx
  have hz := Real.log_nonneg hx
  have hs : √(log x) ≤ (C - c) * √(log x * log (log x)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hy, mul_pow, Real.sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity)] at ht
    linarith only [mul_le_mul_of_nonneg_left ht hy]
  linarith only [hs,hb]

theorem secondary_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, secondaryPremium x ≤ x ^ δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually
    (splitBudget_small (show 0 < δ / 13 by positivity)),
    tendsto_log_atTop.eventually secondary_cut_fits] with x hx hw hv
  have ht : √(log x) ≤ splitBudget (log x) := by
    apply exp_le_exp.mp
    unfold secondaryCut at hv
    linarith only [hv.2]
  rw [secondaryPremium, rpow_def_of_pos hx, exp_le_exp]
  linarith only [ht,hw]
/-- The same secondary cutoff controls both signs, uniformly for all
permitted secondary arguments beyond that cutoff. -/
theorem secondary_tail (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, exp (√(log x)) ≤ v →
      x * primeRemainder P.d P.q₀ (exp v) ≤ 1 ∧
      -(x * primeRemainder P.d 1 (exp v)) ≤ 1 := by
  have hc : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hc
    rw [h] at hw
    norm_num at hw
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((uniform_tail hd hc).and (uniform_tail hd (Nat.coprime_one_left _)))
  have ht := (Real.tendsto_exp_atTop.comp Real.tendsto_sqrt_atTop).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop V,
    eventually_ge_atTop (1:ℝ)] with x hv hx
  intro v h
  change V ≤ exp (√(log x)) at hv
  have hv' : 0 < v := (exp_pos _).trans_le h
  have he : log x ≤ (log v)^2 := (Real.sqrt_le_iff.mp
    ((Real.le_log_iff_exp_le hv').mpr h)).2
  have hh := hV v (by linarith)
  have hx' := zero_le_one.trans hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx').trans (hh.1 x hx he),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx').trans (hh.2 x hx he)

#print axioms secondary_cut_fits
#print axioms secondary_above
#print axioms secondary_small
#print axioms secondary_tail
end
end AegisOmega.Discrete.Lift
