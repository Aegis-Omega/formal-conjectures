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

public import FormalConjecturesUtil.AegisQ20.AegisRadixScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Moving the coefficient inside log leaves enough uniform room for all
powers of log x and for the shift from x to either adjacent mesh point. -/
namespace AegisOmega.Radix
open Real Filter
noncomputable section
variable {C B y : ℝ}

lemma tax_cube (hb : edge < B) (K : ℝ) :
    ∀ᶠ y : ℝ in atTop, K * (tax B y)^3 ≤ y := by
  have hB := (by norm_num : (0:ℝ) < 1000).trans (edge_gt.trans hb)
  filter_upwards [(tax_top hb).eventually ((tendsto_exp_div_pow_atTop 3).eventually_ge_atTop
    (B*K)),room hb] with y hh hr
  change B*K ≤ exp (tax B y) / (tax B y)^3 at hh
  have h₀ := zero_lt_one.trans_le hr.log_min
  have hx := (le_div_iff₀ (pow_pos h₀ 3)).mp hh
  have he : exp (tax B y) = B*y := exp_log (by linarith only [hr.D,hr.large])
  rw [he,mul_assoc] at hx
  exact le_of_mul_le_mul_left hx hB

lemma pay_gap (hb : edge < B) {t M : ℝ} (ht : 0 < t) :
    ∀ᶠ y : ℝ in atTop, 2 * width B y * (M*tax B y) ≤ 10*t*y := by
  filter_upwards [room hb,tax_cube hb (80*M^2/(100*t^2))] with y hr hh
  have hy : 0 < y := by linarith only [hr.large]
  rw [div_mul_eq_mul_div] at hh
  have h := (div_le_iff₀ (by positivity : 0 < 100*t^2)).mp hh
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, mul_pow, hr.width_sq]
  linarith only [mul_le_mul_of_nonneg_right h hy.le]

/-- The exponent loss can be paid uniformly up to y+1. -/
theorem gap (hc : edge < C) (hcb : C < B) (M : ℝ) :
    ∀ᶠ y : ℝ in atTop, ∀ z : ℝ, 1000 ≤ z → z ≤ y+1 →
      tax C z ≤ tax B y ∧ width C z + M*tax B y ≤ width B y := by
  obtain ⟨D,hcd,hdb⟩ := exists_between hcb
  have hb := hc.trans hcb
  have hC := (by norm_num : (0:ℝ)<1000).trans (edge_gt.trans hc)
  have hD := hC.trans hcd
  let t := log (B/D)
  have ht : 0 < t := log_pos ((one_lt_div hD).mpr hdb)
  have hdc := sub_pos.mpr hcd
  filter_upwards [room hb,eventually_ge_atTop (C/(D-C)),
    tax_small hb (by positivity : 0 < t/2),pay_gap (M:=M) hb ht] with y hr hy hsm hpay
  intro z hz hzy
  have hy₀ : 0 < y := by linarith only [hr.large]
  have hz₀ : 0 < z := by linarith only [hz]
  have hd : C*z ≤ D*y := by
    linarith only [(div_le_iff₀ hdc).mp hy,mul_le_mul_of_nonneg_left hzy hC.le]
  have hE : tax C z + t ≤ tax B y := by
    refine (add_le_add_left (Real.log_le_log (by positivity : 0 < C*z) hd) t).trans_eq ?_
    unfold t tax
    rw [← log_mul (by positivity) (by have := hD.trans hdb; positivity)]
    congr 1
    field_simp
  have he₀ : 0 ≤ tax C z := Real.log_nonneg (by
    linarith only [mul_le_mul_of_nonneg_right (edge_gt.trans hc).le hz₀.le,hz])
  refine ⟨by linarith only [hE,ht],?_⟩
  have hsq : width C z ^ 2 + 10*t*y ≤ width B y ^ 2 := by
    rw [hr.width_sq,width,Real.sq_sqrt (by positivity)]
    linarith only [hE,ht,hsm,mul_le_mul_of_nonneg_right hzy he₀,
      mul_le_mul_of_nonneg_right hE hy₀.le]
  have hw : 0 < width B y :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (zero_lt_one.trans_le hr.log_min))
  apply le_of_mul_le_mul_left _ hw
  linarith only [hsq,hpay,sq_nonneg (width B y - width C z)]

#print axioms gap
end
end AegisOmega.Radix
