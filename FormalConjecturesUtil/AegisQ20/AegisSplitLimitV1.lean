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

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The leading coefficient of the logarithmic loss

After division by √(y log y), the square root in the numerator tends
to √22 and the additional logarithm tends to zero.
-/

namespace AegisOmega.Discrete.Lift
open Real Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem split_limit :
    Tendsto (fun y : ℝ => 13 * splitBudget y / √(y * Real.log y))
      atTop (𝓝 ((13 / 3 : ℝ) * √22)) := by
  have ha : Tendsto (fun y : ℝ => (22*y+44)/y) atTop (𝓝 22) := by
    have ht : Tendsto (fun y : ℝ => 44/y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hs : Tendsto (fun y : ℝ => 22 + 44/y) atTop (𝓝 22) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (22:ℝ))).add ht
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    rw [add_div,mul_div_cancel_right₀ _ hy.ne']
  have hb : Tendsto (fun y : ℝ => ell y / log y) atTop (𝓝 1) := by
    have ht : Tendsto (fun y : ℝ => log 20736 / log y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hs : Tendsto (fun y : ℝ => log 20736 / log y + 1) atTop (𝓝 1) := by
      simpa only [zero_add] using ht.add (tendsto_const_nhds (x := (1:ℝ)))
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    rw [ell,Real.log_mul (show (20736:ℝ) ≠ 0 by norm_num) (show y ≠ 0 by linarith),
      add_div,div_self (Real.log_pos hy).ne']
  have hd : Tendsto (fun y : ℝ => ell y / y) atTop (𝓝 0) := by
    have hlog : Tendsto (fun y : ℝ => log y / y) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hs := hb.mul hlog
    rw [mul_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    rw [← mul_div_assoc,div_mul_cancel₀ _ (Real.log_pos hy).ne']
  have h := ((ha.mul hb).sqrt.add (hd.mul hb).sqrt).const_mul (13/3:ℝ)
  simp only [mul_one,Real.sqrt_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
  have hy' : 0 < y := by linarith
  have he : 0 < ell y := by
    unfold ell
    exact Real.log_pos (by linarith)
  change 13 / 3 * (√(((22*y+44)/y) * (ell y/log y)) + √((ell y/y)*(ell y/log y))) =
    13 * splitBudget y / √(y * log y)
  rw [div_mul_div_comm,div_mul_div_comm,← sq (ell y),
    Real.sqrt_div (show 0 ≤ (22*y+44)*ell y by positivity),
    Real.sqrt_div (sq_nonneg (ell y)),Real.sqrt_sq he.le]
  unfold splitBudget side
  ring

theorem split_above {C : ℝ} (hc : (13/3:ℝ)*√22 < C) :
    ∀ᶠ x : ℝ in atTop, 13 * splitBudget (Real.log x) ≤
      C * √(Real.log x * Real.log (Real.log x)) := by
  have h := split_limit.eventually (gt_mem_nhds hc)
  filter_upwards [Real.tendsto_log_atTop.eventually h,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1:ℝ))] with x hx hx₁
  have hp : 0 < log x := by linarith
  have hp' : 0 < log (log x) := Real.log_pos hx₁
  change 13 * splitBudget (log x) / √(log x * log (log x)) < C at hx
  exact (div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hp'))).mp hx |>.le

#print axioms split_limit
#print axioms split_above
end
end AegisOmega.Discrete.Lift
