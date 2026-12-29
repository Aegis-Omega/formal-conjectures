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

public import FormalConjecturesUtil.AegisQ20.AegisRadixPackV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreScaleV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
The largest allowed coefficient is l₀ s ≤ 81s. The defining power
2^s = m^22 and m ≤ 2 exp(y/2) give 81s ≤ (891/log 2)y + 1782.
No condition on the size of a prime power is added.
-/
namespace AegisOmega.Radix
open Real Filter New
noncomputable section

def edge : ℝ := 891 / log 2
def tax (C y : ℝ) := log (C*y)
def width (C y : ℝ) := √(20*y*tax C y)
def budget (C y : ℝ) := (width C y + 3*tax C y)/3

lemma edge_gt : 1000 < edge := by
  apply (lt_div_iff₀ (by positivity : 0 < log 2)).mpr
  linarith only [log_two_lt_d9]

variable {C y : ℝ}

theorem tax_top (hc : edge < C) : Tendsto (tax C) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop
    ((by norm_num : (0:ℝ)<1000).trans (edge_gt.trans hc)))

theorem tax_small (hc : edge < C) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, tax C y ≤ δ*y := by
  have hc' := (by norm_num : (0:ℝ) < 1000).trans (edge_gt.trans hc)
  have h := Real.isLittleO_log_id_atTop.def (show 0 < δ/C by positivity)
  filter_upwards [eventually_ge_atTop (0:ℝ),(tendsto_id.const_mul_atTop hc').eventually h]
    with y hy h₁
  change ‖log (C*y)‖ ≤ δ/C * ‖C*y‖ at h₁
  rw [Real.norm_of_nonneg (mul_nonneg hc'.le hy),←mul_assoc,div_mul_cancel₀ _ hc'.ne'] at h₁
  exact (le_norm_self _).trans h₁

theorem budget_top (hc : edge < C) : Tendsto (budget C) atTop atTop := by
  refine tendsto_atTop.2 fun a ↦ ?_
  filter_upwards [(tax_top hc).eventually_ge_atTop a] with y h
  have h₀ : 0 ≤ width C y := Real.sqrt_nonneg _
  unfold budget
  linarith only [h₀,h]

theorem budget_small (hc : edge < C) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, budget C y ≤ δ*y := by
  filter_upwards [eventually_ge_atTop (0:ℝ),tax_small hc (by positivity : 0 < δ/2),
    tax_small hc (by positivity : 0 < δ^2/20)] with y hy h₁ h₂
  have h : width C y ≤ δ*y := by
    apply sqrt_le_iff.mpr
    exact ⟨by positivity,(mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 20*y)).trans_eq (by ring)⟩
  unfold budget
  linarith only [h,h₁,mul_nonneg hd.le hy]

/-- Only the size of the cut and the cost of the field enter. -/
structure Room (C y : ℝ) : Prop where
  large : 1000 ≤ y
  scale : 1000 < C
  coeff : edge*y + 1782 ≤ C*y
  log_min : 1 ≤ tax C y
  small : budget C y ≤ y/1200

theorem room (hc : edge < C) : ∀ᶠ y : ℝ in atTop, Room C y := by
  have h := sub_pos.mpr hc
  filter_upwards [eventually_ge_atTop (1000:ℝ),eventually_ge_atTop (1782/(C-edge)),
    (tax_top hc).eventually_ge_atTop 1,
    budget_small hc (by positivity : (0:ℝ)<1/1200)] with y hy he ht hb
  exact ⟨hy,edge_gt.trans hc, by linarith only [(div_le_iff₀ h).mp he],ht,
    by linarith only [hb]⟩

lemma Room.D (h : Room C y) : 1000*y ≤ C*y :=
  mul_le_mul_of_nonneg_right h.scale.le (by linarith only [h.large])

lemma Room.coeff_bound (h : Room C y) {s m : ℕ} (hs : s ≠ 0)
    (hm : (m:ℝ) ≤ 2 * exp (y/2)) (hp : 2 ^ s = m ^ 22) :
    (l₀ s : ℝ) ≤ C*y := by
  have hcmp : (2:ℝ)^s ≤ (2 * exp (y/2))^22 := by
    refine le_trans (le_of_eq (show (2:ℝ)^s = (m:ℝ)^22 by exact_mod_cast hp)) ?_
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
  have he := log_le_log (by positivity) hcmp
  rw [log_pow,log_pow,log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
  norm_num only [Nat.cast_ofNat] at he
  have ht : 81*(s:ℝ) ≤ edge*y + 1782 := by
    apply le_of_mul_le_mul_right _ (show 0 < log 2 by positivity)
    unfold edge
    rw [add_mul,mul_right_comm _ y,div_mul_cancel₀ _ (by positivity : log 2 ≠ 0)]
    linarith only [he]
  exact (show (l₀ s : ℝ) ≤ 81*s from mod_cast l₀_le_mul hs).trans (ht.trans h.coeff)

lemma Room.width_sq (h : Room C y) : width C y ^ 2 = 20*y*tax C y :=
  Real.sq_sqrt (mul_nonneg (by linarith only [h.large]) (zero_le_one.trans h.log_min))

lemma Room.dimension (h : Room C y) : ∃ n : ℕ,
    2 ≤ n ∧ (n:ℝ) ≤ C*y ∧ (n:ℝ)*tax C y ≤ width C y + tax C y ∧
    20*y ≤ (n:ℝ)*width C y := by
  have ht := zero_lt_one.trans_le h.log_min
  have hw : 0 < width C y :=
    Real.sqrt_pos.mpr (mul_pos (by linarith only [h.large]) ht)
  let n := ⌈width C y / tax C y⌉₊
  have hn : width C y ≤ (n:ℝ)*tax C y := (div_le_iff₀ ht).mp (Nat.le_ceil _)
  have h₁ : (n:ℝ)*tax C y ≤ width C y + tax C y := by
    have hd := Nat.ceil_lt_add_one (div_nonneg hw.le ht.le)
    exact (mul_le_mul_of_nonneg_right hd.le ht.le).trans_eq
      (by rw [add_mul, div_mul_cancel₀ _ ht.ne', one_mul])
  have h₂ : 20*y ≤ (n:ℝ)*width C y := by
    apply le_of_mul_le_mul_right _ ht
    rw [← h.width_sq, sq, mul_right_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hn hw.le
  have hl := h.small
  unfold budget at hl
  refine ⟨n,?_,?_,h₁,h₂⟩
  · by_contra! he
    have he' : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    linarith only [h₂, mul_le_mul_of_nonneg_right he' hw.le, hl, ht, h.large]
  · linarith only [h₁, le_mul_of_one_le_right (Nat.cast_nonneg n) h.log_min,
      ht, hl, h.D, h.large]

#print axioms room
#print axioms Room.coeff_bound
#print axioms Room.dimension
end
end AegisOmega.Radix
