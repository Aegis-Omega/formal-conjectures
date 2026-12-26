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

public import FormalConjecturesUtil.AegisQ20.AegisShortOrderV1
public import FormalConjecturesUtil.AegisQ20.AegisCoupledScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! # Keep the full field and use the shorter price for both levels -/

namespace AegisOmega.Discrete.Lift
open New Real Filter NumberField
noncomputable section

def fibrePremium (x : ℝ) := exp (12 * fibreBudget (log x) + auxExponent (log x))

theorem shorter_top : Tendsto shorter atTop atTop :=
  tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 10/11)

theorem fibreBudget_top : Tendsto fibreBudget atTop atTop :=
  splitBudget_top.comp shorter_top

theorem fibre_formula {x : ℝ} (hx : 1 < x) :
    fibrePremium x = (3*log x)^26 * (exp (fibreBudget (log x)))^12 := by
  unfold fibrePremium
  rw [exp_add,exp_auxExponent (Real.log_pos hx),← exp_nat_mul,mul_comm]
  norm_num

theorem fibre_cut_fits :
    ∀ᶠ y : ℝ in atTop, 2e6 * y ≤ polyCut y ∧ polyCut y ≤ exp (fibreBudget y) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),aux_small,poly_cut_fits,
      shorter_top.eventually secondary_cut_fits] with y hy ha hh hf
  refine ⟨hh.1, le_trans ?_ hf.2⟩
  have hs : √y / 2 ≤ √(shorter y) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt hy.le]
    unfold shorter
    linarith only [hy]
  unfold polyCut secondaryCut
  rw [← exp_auxExponent hy]
  exact add_le_add_left (Real.exp_le_exp.mpr (ha.trans hs)) _

/-- The prime modulus needs the original y, including the original d and q₀.
The dimension n for this obligation is not the sphere dimension. -/
theorem fibre_prime_scale (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, (n:ℝ) ≤ 2*fibreBudget y ∧
      P.PrimeScale n y (exp (fibreBudget y)) := by
  let a := 99 * (P.q₀:ℝ) * P.d
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : Tendsto (fun y => ell (shorter y)) atTop atTop :=
    Real.tendsto_log_atTop.comp (shorter_top.const_mul_atTop (by norm_num : (0:ℝ) < 20736))
  filter_upwards [shorter_top.eventually (split_prime_scale P),fibre_cut_fits,
      ht.eventually_ge_atTop a, fibreBudget_top.eventually_ge_atTop 2,
      eventually_ge_atTop (1000:ℝ)] with y hbase hf he hw hy
  obtain ⟨_,_,h⟩ := hbase
  let n := ⌈fibreBudget y⌉₊
  have hy' : 0 < y := by linarith
  have hs : 0 ≤ shorter y := by unfold shorter; positivity
  have h₀ : 0 < fibreBudget y := by linarith
  have hw' := h.log_W_le
  rw [log_exp] at hw'
  change 100 * (6 * fibreBudget y + 1) ≤ shorter y at hw'
  have hz : shorter y ≤ y := by unfold shorter; linarith only [hy]
  have hbound : (n:ℝ) ≤ 2*fibreBudget y := by
    have hh : (n:ℝ) < fibreBudget y + 1 := Nat.ceil_lt_add_one h₀.le
    linarith only [hh,hw]
  have hlarge := hf.1.trans hf.2
  refine ⟨n,hbound,?_⟩
  constructor
  · rw [log_exp]
    exact hw'.trans hz
  · exact h.const_le
  · exact hlarge
  · exact h.classNumber_le
  · exact Nat.ceil_pos.mpr h₀
  · linarith only [hbound,hw',hz,hy,hlarge]
  · rw [log_exp]
    have hside : a * y ≤ (side (shorter y)/3)^2 := by
      have h₁ := ha.trans he
      have hm := mul_le_mul_of_nonneg_left he hy'.le
      unfold side
      rw [div_pow, sq_sqrt (by positivity)]
      change y * a ≤ y * ell (shorter y) at hm
      rw [show 22 * shorter y = 20*y by unfold shorter; ring]
      linarith only [hm,h₁,mul_nonneg hy'.le h₁]
    refine hside.trans ((pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) ?_ 2).trans
      ((sq _).trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil (fibreBudget y)) h₀.le)))
    unfold fibreBudget splitBudget side
    linarith only [ha,he]

#print axioms fibre_prime_scale
#print axioms fibre_cut_fits
end
end AegisOmega.Discrete.Lift
