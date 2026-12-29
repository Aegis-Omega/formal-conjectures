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

public import FormalConjecturesUtil.AegisQ20.AegisSplitScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A separate dimension for the prime windows

Write w = splitBudget y and W = exp w. For each fixed modulus and auxiliary
prime, w² eventually exceeds any fixed multiple of y. Thus ⌈w⌉ pays for
the modulus within the range of wide_primes. The same W also controls
the secondary remainder at every logarithmic argument v ≥ W - 1.
-/

namespace AegisOmega.Discrete.Lift
open New Real Filter NumberField
noncomputable section
set_option autoImplicit false

private lemma split_ell_top : Tendsto ell atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 20736))

theorem splitBudget_top : Tendsto splitBudget atTop atTop := by
  refine tendsto_atTop.2 fun c => ?_
  filter_upwards [split_ell_top.eventually_ge_atTop (3*c)] with y hy
  have hs : 0 ≤ side y := Real.sqrt_nonneg _
  unfold splitBudget
  linarith only [hy,hs]

private lemma split_ell_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, ell y ≤ c*y := by
  have scale := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 20736)
  have h := Real.isLittleO_log_id_atTop.def (show 0 < c/20736 by positivity)
  filter_upwards [eventually_ge_atTop (0:ℝ),scale.eventually h] with y hy h₁
  change ‖log (20736*y)‖ ≤ _ * ‖(20736:ℝ)*y‖ at h₁
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 20736*y)] at h₁
  unfold ell
  linarith only [h₁,le_norm_self (log (20736*y))]

theorem splitBudget_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, splitBudget y ≤ c*y := by
  filter_upwards [eventually_ge_atTop (2:ℝ),split_ell_top.eventually_ge_atTop 0,
    split_ell_small hc,split_ell_small (by positivity : 0 < c^2 / 44)] with y hy hl h₁ h₂
  have hs : side y ≤ c*y := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (44*y) * (c^2 / 44 * y) := mul_le_mul (by linarith) h₂ hl (by positivity)
      _ = _ := by ring
  unfold splitBudget
  linarith only [hs,h₁,mul_nonneg hc.le (by linarith : 0 ≤ y)]

private lemma split_square_dominates (M : ℝ) :
    ∀ᶠ y : ℝ in atTop, M*y ≤ splitBudget y ^ 2 := by
  filter_upwards [eventually_ge_atTop (0:ℝ),split_ell_top.eventually_ge_atTop 0,
    split_ell_top.eventually_ge_atTop M] with y hy hl hM
  have hs : 0 ≤ side y := Real.sqrt_nonneg _
  calc
    M*y ≤ (side y / 3)^2 := by
      unfold side
      rw [div_pow,Real.sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hM hy,mul_nonneg hy hl,hl]
    _ ≤ splitBudget y ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by unfold splitBudget; linarith only [hl]) 2

theorem split_prime_scale (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, (n:ℝ) ≤ 2*splitBudget y ∧
      P.PrimeScale n y (exp (splitBudget y)) := by
  filter_upwards [eventually_ge_atTop (1000:ℝ),splitBudget_top.eventually_ge_atTop 2,
    splitBudget_top.eventually_ge_atTop (1e12 * P.constantBound),
    splitBudget_small (by norm_num : (0:ℝ) < 1/1200),
    (Real.tendsto_exp_atTop.comp splitBudget_top).eventually_ge_atTop (2 * classNumber P.K + 2),
    split_square_dominates (99 * P.q₀ * P.d),split_square_dominates 8e6]
    with y hy hw hc hsmall hclass hpay hsize
  have hwpos : 0 < splitBudget y := by linarith only [hw]
  have hlarge : 2e6*y ≤ exp (splitBudget y) := by
    have he : splitBudget y / 2 ≤ exp (splitBudget y / 2) := by
      linarith only [Real.add_one_le_exp (splitBudget y / 2)]
    calc
      _ ≤ (splitBudget y / 2)^2 := by linarith only [hsize]
      _ ≤ exp (splitBudget y / 2)^2 := pow_le_pow_left₀ (by positivity) he 2
      _ = _ := by rw [sq,← Real.exp_add,add_halves]
  let n := ⌈splitBudget y⌉₊
  have hbound : (n:ℝ) ≤ 2*splitBudget y := by
    have hh : (n:ℝ) < splitBudget y + 1 := Nat.ceil_lt_add_one hwpos.le
    linarith only [hh,hw]
  refine ⟨n,hbound,?_⟩
  constructor
  · rw [Real.log_exp]
    linarith only [hsmall,hy]
  · rwa [Real.log_exp]
  · exact hlarge
  · exact hclass
  · exact Nat.ceil_pos.mpr hwpos
  · linarith only [hbound,hsmall,hy,hlarge]
  · rw [Real.log_exp]
    exact hpay.trans ((sq _).trans_le (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (splitBudget y)) hwpos.le))

theorem split_secondary_exponent :
    ∀ᶠ y : ℝ in atTop, ∀ v : ℝ, exp (splitBudget y) - 1 ≤ v → y ≤ (log v)^2 := by
  filter_upwards [splitBudget_top.eventually_ge_atTop 2,split_square_dominates 4] with y hw hsq
  intro v hv
  have he : 2 ≤ exp (splitBudget y) := by
    linarith only [hw,Real.add_one_le_exp (splitBudget y)]
  have hv₀ : 0 ≤ v := by linarith only [he,hv]
  have hu : exp (splitBudget y - 1) ≤ v := by
    rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)]
    linarith only [hv,he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hv₀]
  have hs := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hu)).mpr hu
  have hh : splitBudget y / 2 ≤ log v := by linarith only [hw,hs]
  exact (show y ≤ (splitBudget y / 2)^2 by linarith only [hsq]).trans
    (pow_le_pow_left₀ (by linarith only [hw]) hh 2)

#print axioms splitBudget_top
#print axioms splitBudget_small
#print axioms split_prime_scale
#print axioms split_secondary_exponent
end
end AegisOmega.Discrete.Lift
