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

public import FormalConjecturesUtil.AegisQ20.AegisFixedRealV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreBoundV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Transfer to the existing mesh of fourth powers

Derived from the pinned AegisFibreBoundV1, AegisFibreRiemannV1, and
AEGIS2012/split/proof/AegisSplitRiemannV1.lean at 8db0e426.
The arithmetic geometry and initial analytic lemmas are based on
Levent Alpöge's argument, readable edition by Anthropic, PBC, Apache 2.0.
No previous terminal declaration is imported.
-/
namespace AegisOmega
namespace Discrete.Lift
open New Real Filter

theorem fixed_envelope (P : Parameters) {C : ℝ} (hc : 4 * √20 < C) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (C * √(log x * log (log x))) * √x := by
  filter_upwards [FibreFee.vanishing_ratio P (δ:=1) zero_lt_one,
    fibre_above hc] with x h hx
  rw [one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) (sqrt_nonneg x))

/-- Same envelope for every P, with an absolute coefficient. -/
theorem fixed_18 (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (18 * √(log x * log (log x))) * √x := by
  apply fixed_envelope
  have h : √(20:ℝ) < 18/4 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Passing to a fixed power is only done after proving the real estimate. -/
theorem fixed_power (P : Parameters) {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ x ^ β := by
  have a := sub_pos.mpr hb
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < ((β - 1/2)/18)^2 by positivity)
  filter_upwards [fixed_18 P, tendsto_log_atTop.eventually hlog,
    eventually_gt_atTop (1:ℝ)] with x h h₁ hx
  have hp := zero_lt_one.trans hx
  have hy := Real.log_pos hx
  rw [id_eq,Real.norm_of_nonneg hy.le] at h₁
  have h₂ : log (log x) ≤ ((β - 1/2)/18)^2 * log x :=
    (le_norm_self _).trans h₁
  have hs : √(log x * log (log x)) ≤ (β-1/2)/18 * log x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left h₂ hy.le).trans_eq (by ring)
  apply h.trans
  rw [Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← exp_add, exp_le_exp]
  linarith only [hs]

theorem fixed_samples : SampleInput := by
  intro d inst hd β hb _
  let P : Parameters := ⟨18480, d, dvd_rfl, inst.out, by omega⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (fixed_power P hb)
  let a := |centre d 18480| + density 18480
  have ha : 0 ≤ a := add_nonneg (abs_nonneg _) (density_pos _).le
  have hβ : 0 ≤ β := by linarith
  refine ⟨2^β + a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop X] with r hr hx
  let t := r^4
  have ht : r ≤ t := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast hr.trans ht
  have hr' : (r:ℝ) ≤ t := by exact_mod_cast ht
  have hnode := (node_interval d 18480 t).2
  have hz : ((t:ℝ)+1) * primeRemainder d 18480 ((t:ℝ)+1) ≤ (↑t+1)^β :=
    hX _ ((hx.trans hr').trans (le_add_of_nonneg_right zero_le_one))
  have hu : ((t:ℝ)+1)^β ≤ (2:ℝ)^β * (t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hβ
  have ha' := le_mul_of_one_le_right ha (one_le_rpow ht1 hβ)
  refine ⟨t, le_rfl, Nat.pow_le_pow_left (Nat.le_succ _) 4, ?_⟩
  unfold a at *
  linarith only [hnode, hz, hu, ha', le_abs_self (centre d 18480)]

end Discrete.Lift

/-- Application of the degree-eleven bound with the actual signed prime input. -/
theorem fixed_riemannHypothesis : _root_.RiemannHypothesis := by
  exact Discrete.Lift.rh_of_samples Discrete.Lift.fixed_samples

#check @fixed_riemannHypothesis
#print _root_.RiemannHypothesis
#print fixed_riemannHypothesis
#print axioms Discrete.Lift.fixed_envelope
#print axioms Discrete.Lift.fixed_power
#print axioms Discrete.Lift.fixed_samples
#print axioms fixed_riemannHypothesis
end AegisOmega
