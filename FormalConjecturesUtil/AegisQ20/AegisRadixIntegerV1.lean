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

public import FormalConjecturesUtil.AegisQ20.AegisRadixPlacesV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Feed the smaller field into the original rank and the degree-eleven tail.
The signed remainder is the one in New.Reduction.Zeros.PrimeError. -/
namespace AegisOmega.Radix
open Real Filter New New.Data AegisOmega.Discrete.Lift AegisOmega.FibreFee
noncomputable section

/-- The secondary price and all additive errors are included before interpolation. -/
lemma box {W D L v A X : ℝ} (hw : 1 ≤ W) (hd : 3 ≤ D)
    (hl : 0 ≤ L) (hu : L ≤ W^6 + 1) (hv : v + exp 1000 ≤ D^12)
    (ha : 0 ≤ A) (hd' : 4*A+3 ≤ D) (hx : 1 ≤ X) :
    A * (L^2 * (v + exp 1000)) * X + (1+L) ≤ W^12 * D^13 * X := by
  have h₁ : 1 ≤ W^6 := one_le_pow₀ hw
  have h₂ : L^2 ≤ 4 * W^12 := by
    have hr : L ≤ 2*W^6 := by linarith only [h₁,hu]
    exact (pow_le_pow_left₀ hl hr 2).trans_eq (by ring)
  have wd := zero_le_one.trans hw
  have hx' := zero_le_one.trans hx
  have hd₁ : 1 ≤ D^12 := one_le_pow₀ (by linarith only [hd])
  have hd₀ : 0 ≤ D := by linarith only [hd]
  have hbound : W^6 ≤ W^12 * D^12 * X := by
    have h₃ : W^6 ≤ W^12 := pow_le_pow_right₀ hw (by norm_num)
    exact (h₃.trans (le_mul_of_one_le_right (by positivity) hd₁)).trans
      (le_mul_of_one_le_right (by positivity) hx)
  have hs : 1 + L ≤ 3 * (W^12 * D^12 * X) := by linarith only [hu,h₁,hbound]
  have h₃ : L^2 * (v+exp 1000) ≤ 4 * W^12 * D^12 :=
    (mul_le_mul_of_nonneg_left hv (sq_nonneg L)).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  calc
    _ ≤ A * (4*W^12*D^12)*X + 3 * (W^12 * D^12 * X) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ ha) hx') hs
    _ = (4*A+3)*(W^12 * D^12 * X) := by ring
    _ ≤ D*(W^12 * D^12 * X) := mul_le_mul_of_nonneg_right hd' (by positivity)
    _ = _ := by ring

variable {C : ℝ}

theorem integer_price (P : Parameters) (hc : edge < C) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder P.d P.q₀ n ≤
      exp (4*width C (log n) + 25*tax C (log n)) * √n := by
  let A : ℝ := (18 + 2 * (31/4:ℝ)) * P.q₀.totient
  have ha : 0 ≤ A := by unfold A; positivity
  have natℝ := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := Real.tendsto_log_atTop.comp natℝ
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hcp : 0 < C := (by norm_num : (0:ℝ)<1000).trans (edge_gt.trans hc)
  have ht' := ht.const_mul_atTop hcp
  filter_upwards [ht.eventually (prime_scale P hc),ht.eventually (all_places P hc),
    (budget_top hc |>.comp ht).eventually (wide_primes _ hf),
    ht.eventually (cut_room hc), ht.eventually (room hc),
    natℝ.eventually (fixed_tail P),
    natℝ.eventually (cap_all P (by norm_num : (15:ℝ)/2 < 31/4)),
    ht'.eventually_ge_atTop (4*A+3), ht'.eventually_ge_atTop (exp 1000),
    natℝ.eventually_ge_atTop 1] with n hq hsp hw hct hr ht₁ hc₁ h₄ he hn
  obtain ⟨j,hj,hs⟩ := hq
  obtain ⟨D,hxD,_,_,_,_,_,hv,hL,_⟩ :=
    hs.exists_two_scale_fields hsp hct.1 hct.2 (hw j hj)
  have hdx : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have hlow := hv.1
  unfold cut at hlow
  have ht₂ := ht₁ D.logX₁ (by simpa only [Function.comp_apply,add_sub_cancel_right] using hlow)
  have hsigned := fee_scaled D (by norm_num) (by norm_num) (hc₁ D hdx)
    (hdx.symm ▸ ht₂.1) (hdx.symm ▸ ht₂.2)
  rw [hdx] at hsigned
  let y := log (n:ℝ)
  change Room C y at hr
  change 4*A + 3 ≤ C*y at h₄
  change exp 1000 ≤ C*y at he
  have hD : 3 ≤ C*y := by linarith only [ha,h₄]
  have hD₁ : 1 ≤ C*y := by linarith only [hD]
  have hy := hr.large
  have h₁ : D.logX₁ + exp 1000 ≤ (C*y)^12 := by
    have hh : D.logX₁ ≤ (3*y)^11 + 1 := hv.2
    have hd : 3*y ≤ C*y := by linarith only [hr.D,hy]
    have h₂ := pow_le_pow_left₀ (by linarith only [hy]) hd 11
    have h₃ : C*y ≤ (C*y)^11 := le_self_pow₀ hD₁ (by norm_num)
    rw [pow_succ (C*y) 11]
    linarith only [hh,h₂,h₃,hD₁,he,
      mul_le_mul_of_nonneg_left hD (zero_le_one.trans (hD₁.trans h₃))]
  have hpos : 1 ≤ exp (budget C y) := by
    apply one_le_exp
    unfold budget
    linarith only [hr.log_min,show 0 ≤ width C y from Real.sqrt_nonneg _]
  refine hsigned.trans ((box hpos hD (HasLogBound.pos D).le hL.2 h₁ ha h₄
    (one_le_sqrt.mpr hn)).trans_eq ?_)
  change exp (budget C y)^12 * (C*y)^13 * _ = exp (4*width C y+25*tax C y)*_
  have heq : (C*y)^13 = exp (13 * tax C y) := by
    rw [show (13:ℝ) = ↑(13:ℕ) by norm_num, exp_nat_mul, tax,exp_log (zero_lt_one.trans_le hD₁)]
  rw [heq, ←exp_nat_mul, ←exp_add]
  unfold budget
  push_cast
  ring_nf

#check @integer_price
#print axioms integer_price
end
end AegisOmega.Radix
