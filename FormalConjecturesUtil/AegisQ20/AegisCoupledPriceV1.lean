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

public import FormalConjecturesUtil.AegisQ20.AegisCoupledScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisCoupledTailV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Exact price for the two scales, including the bounded archimedean surcharge

Both ranks, both prices and the remainder term survive in this estimate.
The implicit threshold absorbs the fixed surcharge, never a power of x.
-/
namespace AegisOmega.Discrete.Lift
open New New.Data Real Filter
noncomputable section

private theorem price_box {W Z L v K : ℝ} (hW : 1 ≤ W) (hZ : 0 ≤ Z)
    (hZW : Z ≤ W) (hL : 0 ≤ L) (hL' : L ≤ W^6 + 1)
    (hv : v ≤ Z + 1) (hK : 0 ≤ K) :
    L^2 * (v + K) ≤ W^12 * (Z + (4 * (K+1) + 3)) := by
  have h₁ := one_le_pow₀ hW (n := 6)
  have h₂ : W^6 ≤ W^12 := pow_le_pow_right₀ hW (by norm_num)
  have h₃ : Z ≤ W^6 := hZW.trans (le_self_pow₀ hW (by norm_num))
  have h₄ : L^2 ≤ W^12 + 3*W^6 := calc
    _ ≤ (W^6+1)^2 := pow_le_pow_left₀ hL hL' _
    _ ≤ _ := by linarith only [h₁]
  calc
    _ ≤ L^2 * (Z + 1 + K) := mul_le_mul_of_nonneg_left (by linarith only [hv]) (sq_nonneg _)
    _ ≤ (W^12 + 3*W^6) * (Z + 1 + K) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans h₁),
        mul_le_mul_of_nonneg_right h₂ (show 0 ≤ K+1 by positivity)]

theorem poly_price (P : Parameters) {c : ℝ} (hc : 151 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, ∀ L v : ℝ, 0 ≤ L → L ≤ exp (splitBudget (log x)) ^ 6 + 1 →
      v ≤ polyCut (log x) →
      151 * (P.q₀.totient:ℝ) * (L^2 * (v + exp 1000)) * √x + (1 + L) ≤
        c * polyPremium x * √x := by
  let a := 151 * (P.q₀.totient:ℝ)
  let u := 4 * (exp 1000 + 1) + 3
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : 0 < c - a := sub_pos.mpr hc
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually poly_cut_fits,
    Real.tendsto_log_atTop.eventually_ge_atTop ((a*u+3)/(c-a)+1)] with x hx hf he
  intro L v hL hL' hv
  let W := exp (splitBudget (log x))
  let Z := (3 * log x)^26
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hv' : Z + 1 ≤ W := hf.2
  have hW : 1 ≤ W := by linarith only [hv',hZ]
  have hz : Z ≤ W := by linarith only [hv']
  have hb : L^2 * (v + exp 1000) ≤ W^12 * (Z + u) :=
    price_box hW hZ hz hL hL' hv (exp_pos _).le
  have h₁ : 1 + L ≤ 3 * W^12 := by
    change L ≤ W^6 + 1 at hL'
    linarith only [hL', one_le_pow₀ hW (n:=12),
      show W^6 ≤ W^12 from pow_le_pow_right₀ hW (by norm_num)]
  have h₂ : 1 + L ≤ 3 * W^12 * √x :=
    h₁.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hx.le))
  have h₃ : a*(Z + u) + 3 ≤ c*Z := by
    have hfit : 2e6 * log x ≤ Z + 1 := hf.1
    have hd' : (a*u+3)/(c-a) ≤ Z := by linarith only [he,hfit,Real.log_pos hx]
    linarith only [(div_le_iff₀ hd).mp hd']
  have hid : polyPremium x = W^12 * Z := by
    rw [poly_formula hx, mul_comm]
  rw [hid]
  change a * _ * _ + _ ≤ _
  calc
    _ ≤ a * (W^12 * (Z+u)) * √x + 3 * W^12 * √x :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (sqrt_nonneg _)) h₂
    _ = (a*(Z + u)+3) * (W^12 * √x) := by ring
    _ ≤ (c*Z) * (W^12 * √x) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

/-- The same secondary cutoff controls both signs, uniformly for all
permitted secondary arguments beyond that cutoff. -/
theorem poly_tail (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, (3 * log x)^26 ≤ v →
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
    ((coupled_tail hd hc).and (coupled_tail hd (Nat.coprime_one_left _)))
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop (V+1),
      tendsto_log_atTop.eventually poly_cut_fits] with x hx hv hf
  intro v h
  have hh := hV v (by
    have hfit := hf.1
    unfold polyCut at hfit
    linarith only [hfit,h,hv,Real.log_nonneg hx])
  have hx' := zero_le_one.trans hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx').trans (hh.1 x hx h),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx').trans (hh.2 x hx h)

#print axioms poly_tail
#print axioms poly_price
end
end AegisOmega.Discrete.Lift
