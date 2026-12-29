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

public import FormalConjecturesUtil.AegisQ20.AegisTwoScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisWeightedPrimeV1
public import FormalConjecturesUtil.AegisQ20.AegisFibrePlacesV1
public import FormalConjecturesUtil.AegisQ20.AegisWidePrimesV1

public import FormalConjecturesUtil.AegisQ20.AegisFibreScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisCoupledPriceV1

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

private theorem fibre_box {W Z L v K : ℝ} (hW : 1 ≤ W) (hZ : 0 ≤ Z)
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

theorem fibre_price (P : Parameters) {c : ℝ} (hc : 151 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, ∀ L v : ℝ, 0 ≤ L → L ≤ exp (fibreBudget (log x)) ^ 6 + 1 →
      v ≤ polyCut (log x) →
      151 * (P.q₀.totient:ℝ) * (L^2 * (v + exp 1000)) * √x + (1 + L) ≤
        c * fibrePremium x * √x := by
  let a := 151 * (P.q₀.totient:ℝ)
  let u := 4 * (exp 1000 + 1) + 3
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : 0 < c - a := sub_pos.mpr hc
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually fibre_cut_fits,
    Real.tendsto_log_atTop.eventually_ge_atTop ((a*u+3)/(c-a)+1)] with x hx hf he
  intro L v hL hL' hv
  let W := exp (fibreBudget (log x))
  let Z := (3 * log x)^26
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hv' : Z + 1 ≤ W := hf.2
  have hW : 1 ≤ W := by linarith only [hv',hZ]
  have hz : Z ≤ W := by linarith only [hv']
  have hb : L^2 * (v + exp 1000) ≤ W^12 * (Z + u) :=
    fibre_box hW hZ hz hL hL' hv (exp_pos _).le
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
  have hid : fibrePremium x = W^12 * Z := by
    rw [fibre_formula hx, mul_comm]
  rw [hid]
  change a * _ * _ + _ ≤ _
  calc
    _ ≤ a * (W^12 * (Z+u)) * √x + 3 * W^12 * √x :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (sqrt_nonneg _)) h₂
    _ = (a*(Z + u)+3) * (W^12 * √x) := by ring
    _ ≤ (c*Z) * (W^12 * √x) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring
#print axioms fibre_price
end
end AegisOmega.Discrete.Lift

/-!
Adapted from AEGIS2012/split/proof/AegisSplitIntegerV1.lean at 8db0e426.
# One datum, independent dimensions, and the original signed arithmetic sum

Apply the earlier AEGIS window and uniform tail estimates, obtained using
Alpöge's prime-window arguments (Anthropic edition), at two different scales.
The two dimensions have different purposes, but all prices are incurred by
one admissible datum. Only the threshold and prefactor depend on P.
-/
namespace AegisOmega.Discrete.Lift
open New New.Data Real Filter Finset
noncomputable section

/-- The rank choices, least multiple and both auxiliary logarithms
accompany the price of the exact signed sum on each integer. -/
theorem fibre_witness (P : Parameters) {c : ℝ} (hc : 151 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℕ in atTop,
      let W := exp (fibreBudget (log x))
      let V := polyCut (log x)
      ∃ D : Data P, D.natX = x ∧
        D.natX₁ = ⌊exp V⌋₊ ∧
        IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W ^ 6) < b} D.natB ∧
        IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} D.m ∧
        IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} D.r ∧
        D.logX₁ ∈ Set.Icc (V - 1) V ∧ D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
        (#D.aPlaces : ℝ) ≤ #D.bPlaces * W ^ 6 ∧
        D.x * primeRemainder P.d P.q₀ D.x ≤ c * fibrePremium x * √(x:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  filter_upwards [ht.eventually (fibre_prime_scale P), ht.eventually_ge_atTop 1000,
    (fibreBudget_top.comp ht).eventually (wide_primes _ hf),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (poly_tail P),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (fibre_price P hc),
    ht.eventually fibre_cut_fits] with x hq hy hwindow htail hquote hfit
  obtain ⟨j,hj,hs⟩ := hq
  obtain ⟨D,hxD,_,hsec,hb,hm,hr,hv,hL,hcard⟩ :=
    hs.exists_two_scale_fields (fibre_places hs hy) hfit.1 hfit.2 (hwindow j hj)
  have hdx : D.x = (x:ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have hsmall := htail D.logX₁ (by
    have hlow := hv.1
    unfold polyCut at hlow
    simpa only [Function.comp_apply,add_sub_cancel_right] using hlow)
  have ha := weighted_scaled D (hdx.symm ▸ hsmall.1) (hdx.symm ▸ hsmall.2)
  refine ⟨D,hxD,hsec,hb,hm,hr,hv,hL,hcard,ha.trans ?_⟩
  rw [hdx]
  exact hquote D.logB D.logX₁ (HasLogBound.pos D).le hL.2 hv.2

/-- One-sided estimate at every sufficiently large integer, for fixed parameters. -/
theorem fibre_integer (P : Parameters) {c : ℝ} (hc : 151 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder P.d P.q₀ n ≤
      c * fibrePremium n * √(n:ℝ) := by
  filter_upwards [fibre_witness P hc] with n h
  obtain ⟨D,hd,_,_,_,_,_,_,_,h⟩ := h
  have hdn : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hd)
  rw [hdn] at h
  exact h

#print axioms fibre_witness
#print axioms fibre_integer
end
end AegisOmega.Discrete.Lift
