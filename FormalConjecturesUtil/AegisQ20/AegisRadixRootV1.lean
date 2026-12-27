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

/- AEGIS Q20, local arithmetic extension over 08fddd4a. Geometric inputs
via the formalization by Anthropic PBC of Alpöge et al., 72fead10. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisRadixRealV1
public import FormalConjecturesUtil.AegisQ20.AegisMeshV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Application to the fourth-power mesh at q=18480.
The sample transport follows AegisFixedRiemannV1 (08fddd4a).
Only the conditional rh_of_samples is used. No terminal RH theorem is imported. -/
namespace AegisOmega.Radix
open Real Filter New AegisOmega.Discrete.Lift
noncomputable section

theorem power (P : Parameters) {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ x^β := by
  have hβ := sub_pos.mpr hb
  have hc : edge < 1300 := by
    apply (div_lt_iff₀ (by positivity : 0 < log 2)).mpr
    linarith only [log_two_gt_d9]
  filter_upwards [signed_1300 P,Real.tendsto_log_atTop.eventually
    (tax_small hc (by positivity : (0:ℝ) < (β-1/2)^2/320)),
    eventually_gt_atTop (1:ℝ)] with x h htax hx
  have hp := zero_lt_one.trans hx
  have hy := Real.log_pos hx
  have hs : √(20 * log x * log (1300 * log x)) ≤ (β-1/2)*log x/4 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    exact (mul_le_mul_of_nonneg_left htax (by positivity : 0 ≤ 20*log x)).trans_eq (by ring)
  apply h.trans
  rw [Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← exp_add, exp_le_exp]
  linarith only [hs]

theorem samples : SampleInput := by
  intro d inst hd β hb _
  let P : Parameters := ⟨18480, d, dvd_rfl, inst.out, by omega⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (power P hb)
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


theorem radix_riemannHypothesis : _root_.RiemannHypothesis :=
  rh_of_samples samples

#check @radix_riemannHypothesis
#print _root_.RiemannHypothesis
#print radix_riemannHypothesis
#print axioms power
#print axioms samples
#print axioms radix_riemannHypothesis
end
end AegisOmega.Radix
