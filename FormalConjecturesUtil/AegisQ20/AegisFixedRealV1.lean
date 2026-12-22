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

public import FormalConjecturesUtil.AegisQ20.AegisFixedTailV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreFeeRealV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The same signed estimate, now paying the eleventh power at the auxiliary place.
No assumption on the terminal zeta statement is made.
-/
namespace AegisOmega.FibreFee
open AegisOmega.Discrete.Lift New Real Filter
noncomputable section
theorem fixed_tail (P : Parameters) : Tail P 11 := by
  unfold Tail
  have hc : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hc
    rw [h] at hw
    norm_num at hw
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((AegisOmega.FixedRegion.tail hd hc).and (AegisOmega.FixedRegion.tail hd (Nat.coprime_one_left _)))
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (V+1),
      tendsto_log_atTop.eventually (fits (by norm_num : 2 ≤ 11) (by norm_num))] with x hx hv hf
  intro v h
  have hh := hV v (by
    have hfit := hf.1
    unfold cut at hfit
    linarith only [hfit,h,hv,Real.log_nonneg hx])
  have hx' := zero_le_one.trans hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx').trans (hh.1 x hx h),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx').trans (hh.2 x hx h)


/-- The new prefactor is strict, for fixed parameters, on every large real argument. -/
theorem fixed_real (P : Parameters) {c : ℝ} (hc : 57 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      c * ((3*log x)^11 * exp (fibreBudget (log x))^12) * √x := by
  filter_upwards [all_real P (by norm_num) (by norm_num) (fixed_tail P) hc,
    eventually_gt_atTop (1:ℝ)] with x h hx
  rwa [formula 11 hx] at h

/-- The old, larger profile can now carry **any positive** constant.
The factor by which the auxiliary price falls is exhibited, including at c=57φ. -/
theorem vanishing_ratio (P : Parameters) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      δ * fibrePremium x * √x := by
  let c : ℝ := 57 * (P.q₀.totient:ℝ) + 1
  filter_upwards [fixed_real P (lt_add_one (57 * (P.q₀.totient:ℝ))),
    Real.tendsto_log_atTop.eventually_ge_atTop (c/δ+1),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)] with x h hc hy hx
  have hcx : c ≤ δ * (3 * log x)^15 := by
    rw [mul_comm, ← div_le_iff₀ hd]
    exact le_trans (by linarith only [hc,hy] : c / δ ≤ 3 * log x)
      (le_self_pow₀ (by linarith only [hy]) (by norm_num))
  apply h.trans
  rw [fibre_formula hx]
  have hlog : 0 < log x := log_pos hx
  calc
    _ ≤ (δ * (3 * log x)^15) * ((3 * log x)^11 * exp (fibreBudget (log x))^12) * √x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcx (by positivity)) (by positivity)
    _ = _ := by ring

#print axioms fixed_tail
#print axioms fixed_real
#print axioms vanishing_ratio
end
end AegisOmega.FibreFee
