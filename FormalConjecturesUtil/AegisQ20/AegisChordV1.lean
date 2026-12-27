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

public import FormalConjecturesUtil.AegisQ20.AegisWindowPriceV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! A uniform chord bound at *real* arguments, retaining all prime powers.
The subtraction of the affine term costs nothing. The convex arithmetic
part costs nothing in an upper bound. Only the logarithmic drift remains. -/
namespace AegisOmega.Discrete.Lift
open New Filter Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable (d q : ℕ) [Fact d.Prime] [NeZero q]

private lemma raw {t : ℝ} {N : ℕ} (ht : 0 < t) (hle : t ≤ N) :
    t * primeRemainder d q t =
      (∑ n ∈ Icc 1 N, lambdaKResidueClass d q n * max (t/n-1) 0) -
         density q * (t * log t) - t * (logDerivMean d q 1).re := by
  rw [primeRemainder_eq_sum_posPart ht (Nat.floor_le_of_le hle), mul_sub, mul_sub, mul_sum]
  have ha : t * (log t / q.totient) = density q * (t * log t) := by
    rw [div_eq_mul_inv,density]
    ring
  rw [ha]
  congr 2
  apply sum_congr rfl
  intro n _
  rw [mul_left_comm, posPart_def, mul_max_of_nonneg _ _ ht.le, mul_zero,
    mul_sub, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_self ht.ne']

private lemma hinge {a b x u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hone : u+v = 1) (hx : u*a+v*b = x) :
    max (x/r-1) 0 ≤ u*max (a/r-1) 0 + v*max (b/r-1) 0 := by
  refine max_le ?_ (add_nonneg (mul_nonneg hu (le_max_right ..)) (mul_nonneg hv (le_max_right ..)))
  calc
    _ = u*(a/r-1) + v*(b/r-1) := by rw [← hx, add_div]; ring_nf; linarith only [hone]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hu)
      (mul_le_mul_of_nonneg_left (le_max_left ..) hv)

private lemma entropy {a b x u v : ℝ} (ha : 0 < a) (hx : 0 < x) (hb : 0 < b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hone : u+v = 1) (hav : u*a+v*b = x) :
    u*(a*log a)+v*(b*log b) - x*log x ≤ (x-a)*(b-x)/x := by
  have aux (t : ℝ) (ht : 0 < t) : t * log t - t * log x ≤ t * (t/x - 1) := by
    rw [← mul_sub, ← Real.log_div ht.ne' hx.ne']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ht hx)) ht.le
  calc
    _ = u*(a*log a - a*log x) + v*(b*log b - b*log x) := by
      linear_combination log x * hav
    _ ≤ u*(a*(a/x-1)) + v*(b*(b/x-1)) :=
      add_le_add (mul_le_mul_of_nonneg_left (aux a ha) hu)
        (mul_le_mul_of_nonneg_left (aux b hb) hv)
    _ = _ := by
      field_simp
      linear_combination (a+b-x)*hav - a*b*hone

/-- Unequal gaps and arbitrary real endpoints. No restriction on how many prime
powers lie between the endpoints. -/
theorem signed_chord {a b x u v : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hone : u+v = 1) (hav : u*a+v*b = x) :
    x * primeRemainder d q x ≤
      u * (a * primeRemainder d q a) + v * (b * primeRemainder d q b) +
        density q * ((x-a)*(b-x)/x) := by
  have hx := ha.trans_le hax
  have hb := hx.trans_le hxb
  have hn := Nat.le_ceil b
  have hw : (∑ n ∈ Icc 1 ⌈b⌉₊, lambdaKResidueClass d q n * max (x/n-1) 0) ≤
      u * (∑ n ∈ Icc 1 ⌈b⌉₊, lambdaKResidueClass d q n * max (a/n-1) 0) +
      v * (∑ n ∈ Icc 1 ⌈b⌉₊, lambdaKResidueClass d q n * max (b/n-1) 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm u, mul_left_comm v, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hinge hu hv hone hav) (LandauRows.lambdaKResidueClass_nonneg d q i)
  have he := mul_le_mul_of_nonneg_left (entropy ha hx hb hu hv hone hav) (density_pos q).le
  rw [raw d q hx (hxb.trans hn),raw d q ha (hax.trans (hxb.trans hn)),raw d q hb hn]
  linarith only [hw, he, congrArg (· * (logDerivMean d q 1).re) hav]

/-- Upper samples alone suffice. The price depends on the gap and the density,
not on the number of terms or the size of the log derivative. -/
theorem signed_between {a b x C β : ℝ} (ha : 0 < a) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) (hc : 0 ≤ C) (hp : 0 ≤ β) (ht : β ≤ 1)
    (h₁ : a * primeRemainder d q a ≤ C*a^β)
    (h₂ : b * primeRemainder d q b ≤ C*b^β) :
    x * primeRemainder d q x ≤ C*x^β + density q * ((b-a)^2/(4*x)) := by
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hk := sub_pos.mpr hab
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) hk.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hk.le
  have hone : u+v = 1 := by unfold u v; rw [← add_div]; exact (div_eq_iff hk.ne').mpr (by ring)
  have hav : u*a+v*b = x := by unfold u v; field_simp; ring
  have ht' := (Real.concaveOn_rpow hp ht).2 (Set.mem_Ici.mpr ha.le)
    (Set.mem_Ici.mpr (ha.trans hab).le) hu hv hone
  simp only [smul_eq_mul, hav] at ht'
  refine (signed_chord d q ha hax hxb hu hv hone hav).trans (add_le_add ?_ ?_)
  · linarith only [mul_le_mul_of_nonneg_left h₁ hu, mul_le_mul_of_nonneg_left h₂ hv,
      mul_le_mul_of_nonneg_left ht' hc]
  · apply mul_le_mul_of_nonneg_left _ (density_pos q).le
    have hx := ha.trans_le hax
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2*x-a-b)]) hx.le

#print axioms signed_chord
#print axioms signed_between
end
end AegisOmega.Discrete.Lift
