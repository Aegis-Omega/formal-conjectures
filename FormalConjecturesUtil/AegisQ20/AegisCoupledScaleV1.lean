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

public import FormalConjecturesUtil.AegisQ20.AegisSecondaryProfileV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A polynomial secondary cutoff

We compare directly to both earlier profiles; no assumption on a lower bound
for the arithmetic error is made.
-/

namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section

def auxExponent (y : ℝ) := 26 * log (3*y)
def polyCut (y : ℝ) := (3*y)^26 + 1
def polyPremium (x : ℝ) := exp (12 * splitBudget (log x) + auxExponent (log x))

theorem exp_auxExponent {y : ℝ} (hy : 0 < y) :
    exp (auxExponent y) = (3*y)^26 := by
  unfold auxExponent
  rw [show (26:ℝ) = (↑(26:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log (by positivity)]

theorem poly_formula {x : ℝ} (hx : 1 < x) :
    polyPremium x = (3*log x)^26 * (exp (splitBudget (log x)))^12 := by
  unfold polyPremium
  rw [exp_add,exp_auxExponent (Real.log_pos hx),← exp_nat_mul,mul_comm]
  norm_num

theorem aux_small :
    ∀ᶠ y : ℝ in atTop, auxExponent y ≤ √y / 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ((Real.tendsto_exp_div_pow_atTop 104).comp Real.tendsto_sqrt_atTop).eventually_ge_atTop
      (3 ^ 52)] with y hy hh
  change (3:ℝ)^52 ≤ exp (√y) / (√y)^104 at hh
  rw [show (104:ℕ) = 2*52 by norm_num,pow_mul,Real.sq_sqrt hy.le,
    le_div_iff₀ (by positivity),← mul_pow] at hh
  apply le_div_iff₀ (by norm_num : (0:ℝ) < 2) |>.mpr
  apply Real.exp_le_exp.mp
  rw [mul_comm,show (2:ℝ) = (↑(2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_auxExponent hy,← pow_mul]
  exact hh

theorem poly_cut_fits :
    ∀ᶠ y : ℝ in atTop, 2e6 * y ≤ polyCut y ∧ polyCut y ≤ exp (splitBudget y) := by
  filter_upwards [eventually_ge_atTop (2e6:ℝ),aux_small,secondary_cut_fits] with y hy ha hf
  have hp : 0 < y := by linarith
  constructor
  · calc
      _ ≤ y*y := mul_le_mul_of_nonneg_right hy hp.le
      _ ≤ (3*y)^26 := by
        rw [← sq]
        exact (pow_le_pow_left₀ hp.le (by linarith : y ≤ 3*y) 2).trans
          (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  · apply le_trans _ hf.2
    unfold polyCut secondaryCut
    rw [← exp_auxExponent hp]
    exact add_le_add_left (exp_le_exp.mpr (by linarith only [ha,sqrt_nonneg y])) _

theorem poly_above {C : ℝ} (hc : 4 * √22 < C) :
    ∀ᶠ x : ℝ in atTop, 12 * splitBudget (log x) + auxExponent (log x) ≤
      C * √(log x * log (log x)) := by
  filter_upwards [secondary_above hc,tendsto_log_atTop.eventually aux_small] with x hh ht
  linarith only [hh,ht,sqrt_nonneg (log x)]

/-- A strict asymptotic saving in the bound itself, including its lower order factor. -/
theorem poly_saving :
    ∀ᶠ x : ℝ in atTop, polyPremium x * exp (√(log x) / 2) ≤ secondaryPremium x := by
  filter_upwards [tendsto_log_atTop.eventually aux_small] with x ht
  rw [polyPremium,secondaryPremium,← exp_add,exp_le_exp]
  linarith only [ht]

theorem aux_mono {y z : ℝ} (hy : 0 < y) (hz : y ≤ z) :
    auxExponent y ≤ auxExponent z := by
  unfold auxExponent
  gcongr

theorem aux_next {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, auxExponent (y+1) ≤ auxExponent y + δ := by
  filter_upwards [eventually_ge_atTop (26/δ),eventually_gt_atTop (0:ℝ)] with y hy hp
  rw [div_le_iff₀ hd] at hy
  have hi := Real.log_le_sub_one_of_pos (show 0 < (y+1)/y by positivity)
  rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at hi
  have hδ : 26 * (1/y) ≤ δ := by rw [← mul_div_assoc,mul_one,div_le_iff₀ hp];linarith only [hy]
  unfold auxExponent
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) hp.ne']
  linarith only [hδ,hi]

#print axioms poly_cut_fits
#print axioms poly_saving
#print axioms poly_above
#print axioms aux_next
end
end AegisOmega.Discrete.Lift
