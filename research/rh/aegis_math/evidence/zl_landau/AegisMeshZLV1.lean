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
Copy of FormalConjecturesUtil/AegisQ20/AegisMeshV1.lean (sha256
f8798da075aab347c70b7f18a382c69e8f98c53c3b08d43c38964715d6e4b90c)
for the Landau end over the ZL definitions (HANDOFF §5 Q18).
Changes, made by a script: namespace AegisOmega.Discrete renamed AegisOmega.DiscreteZL;
no `module` keyword, plain imports;
the Alpöge definitions replaced by the ZL ones of the same body (entireL → entL,
logDerivMean → Gq, lambdaKResidueClass → lamK, lambdaKSum → lamSum, primeRemainder →
primeRem; quadTwist is ZL's), and `open New` by the ZL namespace and AegisLandauZLShimV1;
the twist selection taken as the hypothesis `TwistSelection` (the two facts about the prime
that zero_exclusion uses) of zero_exclusion and rh_of_samples.
No other line of a proof changed.
-/


import AegisObstructionZLV1


set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# One sample from each fourth-power interval

This combines the AEGIS fourth-power mesh and the arithmetic curvature bound
with twist selection; in this copy the twist selection of
`Lib.Analytic.QuadraticTwist` is the hypothesis `TwistSelection`. The
reflection step follows the AEGIS argument in `MbrVrdpBridge`.
-/

namespace AegisOmega.DiscreteZL
noncomputable section

lemma spacing {a b : ℕ} (hab : a ≤ b) (h : b ≤ a+2) (p : ℕ) :
    b^(p+1) ≤ a^(p+1) + 2*(p+1)*b^p := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    calc
      _ = b^(p+1)*b := pow_succ ..
      _ ≤ a^(p+1)*b + 2*(p+1)*b^p*b := by
        rw [← add_mul]; exact Nat.mul_le_mul_right b ih
      _ ≤ a^(p+1)*(a+2) + 2*(p+1)*b^p*b := by gcongr
      _ = a^(p+1+1) + 2*(p+1)*b^(p+1) + 2*a^(p+1) := by ring
      _ ≤ a^(p+1+1) + 2*(p+1)*b^(p+1) + 2*b^(p+1) := by gcongr
      _ = _ := by ring

/-- Choose the side on which the tangent points up. For both signs
the distance is O(n^(3/4)). The same sampled bound is used on both. -/
theorem choose_side {F : ℕ → ℝ} (h₀ : F 0 = 0) {C p : ℝ} (hc : 0 ≤ C)
    (_hp : 0 < p) (h : ∀ r : ℕ, 0 < r →
      ∃ t : ℕ, r^4 ≤ t ∧ t ≤ (r+1)^4 ∧ F t ≤ C * (t:ℝ)^p)
    {n : ℕ} (hn : 0 < n) (v : ℝ) :
    ∃ t : ℕ, t ≤ 81*n ∧ F t ≤ C * (t:ℝ)^p ∧
      0 ≤ ((t:ℝ)-n)*v ∧ ((t:ℝ)-n)^2 ≤ 216^2*(n:ℝ)^(3/2:ℝ) := by
  let r := Nat.nthRoot 4 n
  have hr : 1 ≤ r := (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr (by rw [one_pow]; omega)
  have hl : r^4 ≤ n := Nat.pow_nthRoot_le (.inl (by decide))
  have hu : n < (r+1)^4 := Nat.lt_pow_nthRoot_add_one (by decide) n
  have hh (i : ℕ) : ∃ t : ℕ, i^4 ≤ t ∧ t ≤ (i+1)^4 ∧ F t ≤ C * (t:ℝ)^p := by
    by_cases hi : 0 < i
    · exact h i hi
    rw [show i = 0 by omega]
    exact ⟨0,by decide,by decide,by rw [h₀]; positivity⟩
  have aux : ∃ t : ℕ, (r-1)^4 ≤ t ∧ t ≤ (r+2)^4 ∧ F t ≤ C*(t:ℝ)^p ∧
      0 ≤ ((t:ℝ)-n)*v := by
    rcases le_total v 0 with hneg|hpos
    · obtain ⟨t,h₁,h₂,h₃⟩ := hh (r-1)
      rw [Nat.sub_add_cancel hr] at h₂
      exact ⟨t,h₁,h₂.trans (Nat.pow_le_pow_left (by omega) _),h₃,
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h₂.trans hl)) hneg⟩
    obtain ⟨t,h₁,h₂,h₃⟩ := hh (r+1)
    exact ⟨t,(Nat.pow_le_pow_left (by omega : r-1 ≤ r+1) 4).trans h₁,h₂,h₃,
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hu.le.trans h₁)) hpos⟩
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := aux
  have htop : t ≤ 81*n := by
    have he := Nat.pow_le_pow_left (show r+2 ≤ 3*r by omega) 4
    rw [mul_pow] at he
    omega
  have hm : |(t:ℝ)-n| ≤ 216*(r:ℝ)^3 := by
    have hf := spacing (a := r-1) (b := r+1) (by omega) (by omega) 3
    have hg := spacing (a := r) (b := r+2) (by omega) (by omega) 3
    have hv := Nat.pow_le_pow_left (show r+2 ≤ 3*r by omega) 3
    have hw := Nat.pow_le_pow_left (show r+1 ≤ 3*r by omega) 3
    rw [mul_pow] at hv hw
    rw [show (3:ℕ)+1=4 from rfl] at hf hg
    rw [abs_le,neg_le_sub_iff_le_add,sub_le_iff_le_add]
    constructor <;> exact_mod_cast (by omega)
  refine ⟨t,htop,h₃,h₄,?_⟩
  have hr' : (r:ℝ)^4 ≤ n := by exact_mod_cast hl
  have hs := Real.rpow_le_rpow (by positivity) hr' (by norm_num : (0:ℝ) ≤ 3/2)
  rw [← Real.rpow_natCast_mul (by positivity),
    show (↑(4:ℕ):ℝ)*(3/2) = ↑(3*2:ℕ) by norm_num,Real.rpow_natCast,pow_mul] at hs
  have hm' := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs,mul_pow] at hm'
  exact hm'.trans (mul_le_mul_of_nonneg_left hs (by positivity))

end
end AegisOmega.DiscreteZL

/-! A one-sided discrete tangent inequality with a uniform constant.
The positive masses contribute with the good sign on *both* sides.
Even the step down to t=0 costs only ν(t-n)^2/n. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

private lemma left_weight {n t i : ℝ} (ht : 0 ≤ t) (hi : t+1 ≤ i) (hn : i ≤ n)
    {a v : ℝ} (hv : 0 ≤ v) (ha : -v ≤ a) :
    -v * (n-t) ≤ n * (a - (t+1) * (a/i)) := by
  have hi' : 0 < i := by linarith
  have hn' : 0 < n := hi'.trans_le hn
  have hw : n * (1 - (t+1)/i) ≤ n-t := by
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_sub_iff_left,le_div_iff₀ hi']
    nlinarith [mul_le_mul_of_nonneg_right hn ht]
  have hw₀ : 0 ≤ n * (1 - (t+1)/i) :=
    mul_nonneg hn'.le (sub_nonneg.mpr ((div_le_one hi').mpr hi))
  refine (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr hv)).trans ?_
  exact (mul_le_mul_of_nonneg_right ha hw₀).trans_eq (by ring)

private lemma right_weight {n t i : ℝ} (hn : 0 < n) (hi : n+1 ≤ i) (ht : i ≤ t)
    {a v : ℝ} (hv : 0 ≤ v) (ha : -v ≤ a) :
    -v * (t-n) ≤ n * ((t+1) * (a/i) - a) := by
  have hi' : 0 < i := by linarith
  have hw : n * ((t+1)/i - 1) ≤ t-n := by
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_sub_iff_right,div_le_iff₀ hi']
    nlinarith [mul_le_mul_of_nonneg_left hi (show 0 ≤ t by linarith)]
  have hw₀ : 0 ≤ n * ((t+1)/i - 1) :=
    mul_nonneg hn.le (sub_nonneg.mpr ((one_le_div hi').mpr (by linarith)))
  refine (mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr hv)).trans ?_
  exact (mul_le_mul_of_nonneg_right ha hw₀).trans_eq (by ring)

lemma tangent {a : ℕ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ i : ℕ, 0 < i → -v ≤ a i) (k : ℝ) {n : ℕ} (hn : 0 < n) (t : ℕ) :
    -v * ((t:ℝ)-n)^2 ≤ n * (area a k t - area a k n - ((t:ℝ)-n) * slope a k n) := by
  have hi : area a k t - area a k n - ((t:ℝ)-n) * slope a k n =
      ((t:ℝ)+1)*(harmonicMass a t-harmonicMass a n)-(pref a t-pref a n) := by
    rw [area_formula,area_formula,slope,if_neg hn.ne']
    ring
  rw [hi]
  rcases le_total n t with h|h
  · unfold harmonicMass
    rw [prefix_sub h, prefix_sub h,mul_sum,← sum_sub_distrib,mul_sum]
    have hh := sum_le_sum (s := Ioc n t) (fun i hi =>
      right_weight (a:=a i) (n:=(n:ℝ)) (t:=(t:ℝ)) (i:=(i:ℝ))
        (by exact_mod_cast hn)
        (by exact_mod_cast (mem_Ioc.mp hi).1) (by exact_mod_cast (mem_Ioc.mp hi).2)
        hv (ha i (hn.trans (mem_Ioc.mp hi).1)))
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h] at hh
    exact le_trans (le_of_eq (by ring)) hh
  · rw [show ((t:ℝ)+1)*(harmonicMass a t-harmonicMass a n)-(pref a t-pref a n) =
      (pref a n-pref a t)-((t:ℝ)+1)*(harmonicMass a n-harmonicMass a t) by ring]
    unfold harmonicMass
    rw [prefix_sub h,prefix_sub h,mul_sum,← sum_sub_distrib,mul_sum]
    have hh := sum_le_sum (s := Ioc t n) (fun i hi =>
      left_weight (a:=a i) (n:=(n:ℝ)) (t:=(t:ℝ)) (i:=(i:ℝ))
        (by positivity) (by exact_mod_cast (mem_Ioc.mp hi).1)
        (by exact_mod_cast (mem_Ioc.mp hi).2) hv (ha i (by have := (mem_Ioc.mp hi).1; omega)))
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,Nat.cast_sub h] at hh
    exact le_trans (le_of_eq (by ring)) hh

#print axioms tangent

end
end AegisOmega.DiscreteZL.Lift

/-! Link the one-sided curvature bound to the actual fourth-power
mesh used for AEGIS MBR, including its constant. Only one sample
per sufficiently late interval; the exponent loss is exactly 1/2. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

def Corners (F : ℕ → ℝ) (β : ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ r : ℕ in atTop, ∃ t : ℕ, r^4 ≤ t ∧ t ≤ (r+1)^4 ∧ F t ≤ C * (t:ℝ)^β

lemma fill {F : ℕ → ℝ} {β : ℝ} (hb : 0 ≤ β) (h : Corners F β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r →
      ∃ t : ℕ, r^4 ≤ t ∧ t ≤ (r+1)^4 ∧ F t ≤ C * (t:ℝ)^β := by
  obtain ⟨C,hc,hh⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  let A := ∑ i ∈ range N, |F (i^4)|
  have hp : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+A, by positivity,?_⟩
  intro r hr
  by_cases hn : N ≤ r
  · obtain ⟨t,h₁,h₂,h₃⟩ := hN r hn
    exact ⟨t,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp)
      (by positivity))⟩
  refine ⟨r^4,le_rfl,Nat.pow_le_pow_left (by omega) _,?_⟩
  have hu : F (r^4) ≤ A := (le_abs_self _).trans
    (single_le_sum (f:=fun i => |F (i^4)|) (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega)))
  have hr' : 1 ≤ (↑(r^4:ℕ) : ℝ) := by exact_mod_cast one_le_pow₀ hr (n:=4)
  exact (hu.trans (le_add_of_nonneg_left hc)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hr' hb))

theorem upper_of_corners {a : ℕ → ℝ} {v k β : ℝ} (hv : 0 ≤ v)
    (ha : ∀ i : ℕ, 0 < i → -v ≤ a i)
    (hb : 1/2 ≤ β) (h : Corners (area a k) β) : Cap (area a k) β := by
  have hp : 0 < β := by linarith
  obtain ⟨C,hc,hC⟩ := fill hp.le h
  refine ⟨C*81^β + v*216^2, by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  have h₀ : area a k 0 = 0 := prefix_zero _
  obtain ⟨t,ht,hcost,hdir,hgap⟩ := choose_side h₀ hc hp hC hn (slope a k n)
  have h₁ := hcost.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (show (t:ℝ) ≤ 81*n by exact_mod_cast ht) hp.le) hc)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 81) hn'.le] at h₁
  have h₂ : ((t:ℝ)-n)^2 ≤ 216^2 * ((n:ℝ)^β * n) := by
    refine hgap.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_add_one hn'.ne']
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  apply le_of_mul_le_mul_left _ hn'
  linarith only [tangent hv ha k hn t, mul_le_mul_of_nonneg_left h₁ hn'.le,
    mul_nonneg hn'.le hdir, mul_le_mul_of_nonneg_left h₂ hv]

theorem cap_of_corners {d q : ℕ} [Fact d.Prime] [NeZero q] {β : ℝ}
    (hb : 1/2 ≤ β) (h : Corners (volume d q) β) : Cap (volume d q) β := by
  refine upper_of_corners (density_pos q).le ?_ hb h
  intro n hn
  rw [flow,if_neg hn.ne']
  linarith [AegisOmega.ZLShim.lambdaKResidueClass_nonneg d q n]

#print axioms cap_of_corners

end
end AegisOmega.DiscreteZL.Lift

/-! Final discrete criterion. Only one exponent and a single auxiliary
prime are used for each test point. Twist selection is attributed to
Alpöge et al., Lib.Analytic.QuadraticTwist (unconditional density
estimate); reflection is from the AEGIS MbrVrdpBridge argument. -/
namespace AegisOmega.DiscreteZL.Lift
open Finset Filter
noncomputable section

open AegisOmega.GqAnalytic AegisOmega.ZLShim Complex

def SampleInput : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 →
    ∀ β : ℝ, 1/2 < β → β < 1 → Corners (volume d 18480) β

lemma residue_class {d : ℕ} (hd : d % 18480 = 9239) :
    d % 8 = 7 ∧ Nat.Coprime 18480 d := by
  refine ⟨by omega,?_⟩
  change Nat.gcd 18480 d = 1
  rw [Nat.gcd_rec,hd]
  decide

lemma in_class {d : ℕ} (h : (d:ZMod 18480) = (↑(9239:ℕ):ZMod 18480)) :
    d % 18480 = 9239 := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact h

/-- What `zero_exclusion` uses of the choice of the prime: for `1/2 < β < re s`, a prime `d` of
the class `9239` mod `18480` such that no twist `ξ (·/d)`, `ξ` mod `18480`, vanishes at a real point
right of `β` or at `s`. Alpöge et al. prove the whole box `β ≤ re`, `|im| ≤ H`
(`exists_entireL_quadTwist_ne_zero`, `Lib.Analytic.QuadraticTwist`); here it is a hypothesis. -/
def TwistSelection : Prop :=
  ∀ (s : ℂ) {β : ℝ}, 1/2 < β → β < s.re → ∃ d : Nat.Primes,
    ((d : ℕ) : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) ∧
    (∀ x : ℝ, β < x → ∀ ξ : DirichletCharacter ℂ 18480, entL (quadTwist ξ d) x ≠ 0) ∧
    ∀ ξ : DirichletCharacter ℂ 18480, entL (quadTwist ξ d) s ≠ 0

theorem zero_exclusion (hT : TwistSelection) (h : SampleInput) (s : ℂ) (hs : 1/2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h₁ : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h₁
  obtain ⟨β,hβ,hβs⟩ := exists_between hs
  have hβ' := hβs.trans (lt_of_not_ge h₁)
  obtain ⟨d, hd, hreal, hpoint⟩ := hT s hβ hβs
  have hd' := in_class hd
  obtain ⟨hm,hcop⟩ := residue_class hd'
  have : Fact (d:ℕ).Prime := ⟨d.2⟩
  have hd₂ : (d:ℕ) ≠ 2 := by omega
  refine no_zero_of_cap hd₂ hcop hβ.le (cap_of_corners hβ.le (h d hd' β hβ hβ'))
    (fun x hx ψ => hreal x hx ψ) hβs
    (fun ψ => hpoint ψ) ?_
  rintro rfl
  exact h₁ le_rfl

theorem rh_of_samples (hT : TwistSelection) (h : SampleInput) : _root_.RiemannHypothesis := by
  intro s hs htrivial hs1
  have hupper := zero_exclusion hT h
  have hle : s.re ≤ 1/2 := by
    by_contra! h
    exact hupper s h hs
  have hge : 1/2 ≤ s.re := by
    by_contra! h
    have hs0 : s ≠ 0 := by
      intro e
      subst s
      rw [riemannZeta_zero] at hs
      norm_num at hs
    have hΓ : Gammaℝ s ≠ 0 := by
      intro hg
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
      cases n with
      | zero => exact hs0 (by simpa using hn)
      | succ n =>
        apply htrivial
        refine ⟨n, ?_⟩
        push_cast at hn
        calc s = -(2 * ((n : ℂ) + 1)) := hn
             _ = -2 * ((n : ℂ) + 1) := by ring
    have hc : completedRiemannZeta s = 0 := by
      have he := (div_eq_iff hΓ).mp ((riemannZeta_def_of_ne_zero hs0).symm.trans hs)
      simpa using he
    have ht : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hz : riemannZeta (1-s) = 0 := by
      rw [riemannZeta_def_of_ne_zero ht, completedRiemannZeta_one_sub, hc, zero_div]
    apply hupper (1-s) ?_ hz
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  exact le_antisymm hle hge

#print axioms zero_exclusion
#print axioms rh_of_samples

end
end AegisOmega.DiscreteZL.Lift
