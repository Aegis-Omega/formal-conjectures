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

public import FormalConjecturesUtil.AegisQ20.AegisFibreRealV1
public import FormalConjecturesUtil.AegisQ20.AegisSplitLimitV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Adapted from AEGIS2012/split/proof/AegisSplitBoundV1.lean at 8db0e426.
# A common envelope for all fixed conductors

The quantifiers have the order P, C, X₀, x. The threshold X₀ is not
assumed uniform as P varies. All powers of primes and all signs remain
those of New.primeRemainder. The estimate is one-sided.
-/
namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section

/-- The short spherical logarithm costs √(10/11) of the full leading
term. The auxiliary argument and the arithmetic remainder still use x. -/
theorem fibre_above {C : ℝ} (hc : 4 * √20 < C) :
    ∀ᶠ x : ℝ in atTop, 12 * fibreBudget (log x) + auxExponent (log x) ≤
      C * √(log x * log (log x)) := by
  let t : ℝ := 10/11
  have ht : 0 < t := by unfold t; norm_num
  have hp : 0 < C := lt_trans (by positivity) hc
  have hb : 4 * √22 < C / √t := by
    rw [lt_div_iff₀ (by positivity),mul_assoc,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 22),
      show 22*t=20 by unfold t; norm_num]
    exact hc
  have htop := Real.tendsto_exp_atTop.comp (shorter_top.comp Real.tendsto_log_atTop)
  filter_upwards [htop.eventually (secondary_above hb),
      tendsto_log_atTop.eventually aux_small, tendsto_log_atTop.eventually_ge_atTop 2] with x h hx h₂
  let y := log x
  have hy : 0 < y := by unfold y; linarith only [h₂]
  have hty : t*y ≤ y := by unfold t; linarith only [hy]
  have h₁ : √y/2 ≤ √(t*y) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,Real.sq_sqrt hy.le]
    unfold t
    linarith only [hy]
  have hs : √(t*y*log (t*y)) ≤ √t * √(y*log y) := by
    rw [← Real.sqrt_mul ht.le,← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) hty) (by positivity))
  simp only [Function.comp_apply, Real.log_exp] at h
  change 12 * splitBudget (t*y) + √(t*y) ≤ (C / √t) * √(t*y*log (t*y)) at h
  calc
    _ ≤ 12 * splitBudget (t*y) + √(t*y) := add_le_add le_rfl (hx.trans h₁)
    _ ≤ _ := h
    _ ≤ (C / √t) * (√t * √(y*log y)) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity : √t ≠ 0)]

theorem fibre_envelope (P : Parameters) {C : ℝ} (hc : 4 * √20 < C) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (C * √(log x * log (log x))) * √x := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  let a := 151 * (P.q₀.totient:ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun x : ℝ => √(log x * log (log x))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [fibre_real P (lt_add_one (151 * (P.q₀.totient:ℝ))),
    fibre_above hb, ht.eventually_ge_atTop (log a / (C-b))] with x h h₁ h₂
  have he := (div_le_iff₀ (sub_pos.mpr hbc)).mp h₂
  have h₃ : a * fibrePremium x ≤ exp (C * √(log x * log (log x))) := by
    unfold fibrePremium
    rw [← Real.log_le_iff_le_exp (by positivity), log_mul ha.ne' (exp_pos _).ne',log_exp]
    linarith only [he,h₁]
  exact h.trans (mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg _))

/-- Same envelope for every P, with an absolute coefficient. -/
theorem fibre_18 (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (18 * √(log x * log (log x))) * √x := by
  apply fibre_envelope
  have h : √(20:ℝ) < 18/4 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Passing to a fixed power is only done after proving the real estimate. -/
theorem fibre_power (P : Parameters) {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ x ^ β := by
  have a := sub_pos.mpr hb
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < ((β - 1/2)/18)^2 by positivity)
  filter_upwards [fibre_18 P, tendsto_log_atTop.eventually hlog,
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

#print axioms fibre_envelope
#print axioms fibre_18
#print axioms fibre_power
end
end AegisOmega.Discrete.Lift
