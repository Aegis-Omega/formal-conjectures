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

module

public import Mathlib

@[expose] public section

/-!
# AEGIS Ω: the Pólya–Vinogradov inequality

For a Dirichlet character `χ ≠ 1` modulo `q` and every `X`,
`‖∑_{0 < v ≤ X} χ v‖ ≤ 2 √q (1 + log q)` (`polya_vinogradov`). For a primitive `χ` and `q ≠ 1` the
bound is `√q (1 + log q)` (`norm_sum_le_of_isPrimitive`). Only Mathlib is used.

* The transform `a ↦ ∑ₓ χ x e(a x)` of a primitive character is `χ⁻¹ · τ(χ)` (Mathlib's
  `gaussSum_mulShift_of_isPrimitive`). Parseval (`sum_norm_sq_transform`) then gives
  `‖τ(χ)‖ = √q` (`norm_gaussSum_of_isPrimitive`).
* Fourier inversion (`inversion`) writes `q χ(n) = τ(χ) ∑ₐ χ⁻¹(a) e(-a n)`. Summing over
  `0 < n ≤ X` leaves geometric sums, each at most `2 / ‖e(b) - 1‖`, and by Jordan's inequality
  these add up to at most `q (1 + log q)` (`sum_two_div_norm_sub_one_le`).
* A character `χ ≠ 1` agrees with its primitive character modulo the conductor `c ≥ 2` on the
  integers prime to `q`. Möbius inversion over the divisors `e` of `q` leaves only the `e` prime
  to `c`, which divide `q / c`; there are at most `2 √(q / c)` of them (`card_divisors_le`).

Two short lemmas that grh-lean proves next to these are here too:
`exists_isPrimitive_changeLevel_eq` (every character is induced by its primitive character) and
`prod_euler_factor_ne_zero` (off `re s = 0` no Euler factor `1 - χ(p) p^(-s)` vanishes).

The five statements have the types and binders of grh-lean's `New.polya_vinogradov`,
`New.norm_sum_le_of_isPrimitive`, `New.norm_gaussSum_of_isPrimitive`,
`New.exists_isPrimitive_changeLevel_eq` and `New.prod_euler_factor_ne_zero`
(`research/rh/aegis_math/alpoge_map/twist/Audit.lean`), so a user can switch by changing the
namespace. The proofs are written here and use no grh-lean code. Evidence kind: `lean_kernel`.
-/

namespace AegisOmega.Twist

open Finset ZMod DirichletCharacter Complex
open scoped ComplexConjugate

noncomputable section

variable {q : ℕ} [NeZero q]

/-! ### Additive characters and Parseval -/

/-- Orthogonality of the additive characters of `ZMod q`. -/
lemma sum_stdAddChar_mul (b : ZMod q) :
    ∑ a : ZMod q, stdAddChar (a * b) = if b = 0 then (q : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (isPrimitive_stdAddChar q), ZMod.card]
  split_ifs <;> simp

/-- Parseval for the transform `a ↦ ∑ₓ f x e(a x)`, in product form. -/
lemma sum_mul_conj_transform (f : ZMod q → ℂ) :
    ∑ a : ZMod q, (∑ x, f x * stdAddChar (a * x)) * conj (∑ y, f y * stdAddChar (a * y)) =
      q * ∑ x, f x * conj (f x) := by
  have hc (x y : ZMod q) :
      ∑ a : ZMod q, stdAddChar (a * x) * conj (stdAddChar (a * y)) =
        if x = y then (q : ℂ) else 0 := by
    have h (a : ZMod q) :
        stdAddChar (a * x) * conj (stdAddChar (a * y)) = stdAddChar (a * (x - y)) := by
      rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]
    simp_rw [h, sum_stdAddChar_mul, sub_eq_zero]
  calc _ = ∑ a : ZMod q, ∑ x, ∑ y,
        f x * conj (f y) * (stdAddChar (a * x) * conj (stdAddChar (a * y))) := by
        refine sum_congr rfl fun a _ => ?_
        rw [map_sum, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [map_mul (starRingEnd ℂ)]
        ring
    _ = ∑ x, ∑ y, f x * conj (f y) *
        ∑ a : ZMod q, stdAddChar (a * x) * conj (stdAddChar (a * y)) := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => (mul_sum _ _ _).symm
    _ = _ := by
        simp_rw [hc, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, mul_sum]
        exact sum_congr rfl fun x _ => by ring

/-- Parseval for the transform `a ↦ ∑ₓ f x e(a x)`. -/
lemma sum_norm_sq_transform (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ x, f x * stdAddChar (a * x)‖ ^ 2 = q * ∑ x, ‖f x‖ ^ 2 := by
  have h := sum_mul_conj_transform f
  simp only [mul_conj, normSq_eq_norm_sq] at h
  exact_mod_cast h

/-- Fourier inversion: `∑ₐ e(-a n) ∑ₓ f x e(a x) = q f n`. -/
lemma inversion (f : ZMod q → ℂ) (n : ZMod q) :
    ∑ a : ZMod q, stdAddChar (-(a * n)) * ∑ x, f x * stdAddChar (a * x) = q * f n := by
  calc _ = ∑ x, f x * ∑ a : ZMod q, stdAddChar (a * (x - n)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
        rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
    _ = _ := by
        simp_rw [sum_stdAddChar_mul, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ,
          if_true]
        ring

/-! ### The Gauss sum of a primitive character -/

variable {χ : DirichletCharacter ℂ q}

/-- `‖χ a‖ ^ 2` is `1` on units and `0` elsewhere. -/
lemma norm_sq_apply (χ : DirichletCharacter ℂ q) (a : ZMod q) :
    ‖χ a‖ ^ 2 = if IsUnit a then 1 else 0 := by
  split_ifs with ha
  · have h := χ.unit_norm_eq_one ha.unit
    rw [IsUnit.unit_spec] at h
    rw [h, one_pow]
  · rw [MulChar.map_nonunit χ ha, norm_zero]
    norm_num

/-- The transform of a primitive character is `χ⁻¹ · τ(χ)`. -/
lemma transform_eq (hχ : χ.IsPrimitive) (a : ZMod q) :
    ∑ x, χ x * stdAddChar (a * x) = χ⁻¹ a * gaussSum χ stdAddChar := by
  rw [← gaussSum_mulShift_of_isPrimitive stdAddChar hχ a]
  simp [gaussSum, AddChar.mulShift_apply]

/-- The Gauss sum of a primitive character modulo `q` has norm `√q`. -/
theorem norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) :
    ‖gaussSum χ stdAddChar‖ = √q := by
  have hp := sum_norm_sq_transform (χ : ZMod q → ℂ)
  simp_rw [transform_eq hχ, norm_mul, mul_pow, norm_sq_apply, ← sum_mul] at hp
  set U : ℝ := ∑ a : ZMod q, if IsUnit a then (1 : ℝ) else 0
  have hU : 0 < U :=
    lt_of_lt_of_le (by simp)
      (single_le_sum (f := fun a : ZMod q => if IsUnit a then (1 : ℝ) else 0)
        (fun a _ => by split_ifs <;> norm_num) (mem_univ 1))
  have hsq : ‖gaussSum χ stdAddChar‖ ^ 2 = q := by
    have := hp.trans (mul_comm _ _)
    exact mul_left_cancel₀ hU.ne' this
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For primitive `χ`: `q χ(n) = τ(χ) ∑ₐ χ⁻¹(a) e(-a n)`. -/
lemma mul_apply_eq (hχ : χ.IsPrimitive) (n : ZMod q) :
    (q : ℂ) * χ n = gaussSum χ stdAddChar * ∑ a : ZMod q, χ⁻¹ a * stdAddChar (-(a * n)) := by
  rw [← inversion, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [transform_eq hχ]
  ring

/-! ### Geometric sums -/

/-- A geometric sum with ratio of norm one is at most `2 / ‖ζ - 1‖`. -/
lemma norm_sum_pow_le {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, ζ ^ v‖ ≤ 2 / ‖ζ - 1‖ := by
  have hrec : (ζ - 1) * ∑ v ∈ Ioc 0 X, ζ ^ v = ζ ^ (X + 1) - ζ := by
    induction X with
    | zero => simp
    | succ X ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le X), mul_add, ih]
      ring
  have hpos : 0 < ‖ζ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  rw [le_div_iff₀ hpos, mul_comm, ← norm_mul, hrec]
  calc ‖ζ ^ (X + 1) - ζ‖ ≤ ‖ζ ^ (X + 1)‖ + ‖ζ‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hζ, one_pow]; norm_num

/-- Jordan's inequality in the form `2 x (1 - x) ≤ sin (π x)` on `[0, 1]`. -/
lemma two_mul_mul_one_sub_le_sin {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 / 2) with h | h
  · have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])
    have : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    nlinarith
  · have hj := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have hs : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub]
    have : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    nlinarith

/-- The value of `e(k) - 1` for `0 < k < q`: it is nonzero, and `2 / ‖e(k) - 1‖` is at most
`(q / 2) (1 / k + 1 / (q - k))`. -/
lemma two_div_norm_sub_one_le {k : ℕ} (hk0 : 0 < k) (hkq : k < q) :
    0 < ‖stdAddChar (k : ZMod q) - 1‖ ∧
      2 / ‖stdAddChar (k : ZMod q) - 1‖ ≤ q / 2 * (1 / k + 1 / (q - k : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hk0.trans hkq
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk0
  have hkq' : (k : ℝ) < q := by exact_mod_cast hkq
  set x : ℝ := k / q
  have hx0 : 0 < x := div_pos hkr hq
  have hx1 : x < 1 := (div_lt_one hq).2 hkq'
  have he : stdAddChar (k : ZMod q) = exp (I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
    have := stdAddChar_coe (N := q) (k : ℤ)
    rw [Int.cast_natCast, Int.cast_natCast] at this
    rw [this]
    congr 1
    simp only [x]
    push_cast
    ring
  have hsin : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hn : ‖stdAddChar (k : ZMod q) - 1‖ = 2 * Real.sin (Real.pi * x) := by
    rw [he, norm_exp_I_mul_ofReal_sub_one,
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs, abs_of_pos (by positivity)]
  refine ⟨by rw [hn]; positivity, ?_⟩
  rw [hn]
  have hj := two_mul_mul_one_sub_le_sin hx0.le hx1.le
  have hqk : (0 : ℝ) < q - k := by linarith
  have hprod : 0 < 2 * x * (1 - x) := by
    have : 0 < 1 - x := by linarith
    positivity
  calc 2 / (2 * Real.sin (Real.pi * x)) = 1 / Real.sin (Real.pi * x) := by
        field_simp
    _ ≤ 1 / (2 * x * (1 - x)) := one_div_le_one_div_of_le hprod hj
    _ = q / 2 * (1 / k + 1 / (q - k : ℝ)) := by
        simp only [x]
        field_simp
        ring

/-- `∑_{0 < k < q} 1 / k ≤ 1 + log q`. -/
lemma sum_Ioo_inv_le (q : ℕ) : ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) ≤ 1 + Real.log q := by
  have hsub : Ioo 0 q ⊆ Icc 1 q := fun k hk => by
    simp only [mem_Ioo] at hk
    simp only [mem_Icc]
    omega
  calc ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) ≤ ∑ k ∈ Icc 1 q, (1 / (k : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity
    _ = (harmonic q : ℝ) := by
        simp [harmonic_eq_sum_Icc]
    _ ≤ 1 + Real.log q := harmonic_le_one_add_log q

/-- The sum over `b ≠ 0` of the bounds for the geometric sums: `∑ 2 / ‖e(b) - 1‖ ≤ q (1 + log q)`. -/
lemma sum_two_div_norm_sub_one_le :
    ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ ≤ q * (1 + Real.log q) := by
  -- Index the nonzero classes by `0 < k < q`.
  have hre : ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ =
      ∑ k ∈ Ioo 0 q, 2 / ‖stdAddChar (k : ZMod q) - 1‖ := by
    refine sum_nbij' (fun b => b.val) (fun k => (k : ZMod q)) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      simp only [mem_erase, mem_univ, and_true] at hb
      simp only [mem_Ioo]
      exact ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).2 hb), ZMod.val_lt b⟩
    · intro k hk
      simp only [mem_Ioo] at hk
      simp only [mem_erase, mem_univ, and_true, ne_eq]
      intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hk.2, ZMod.val_zero] at this
      omega
    · intro b _
      exact ZMod.natCast_zmod_val b
    · intro k hk
      simp only [mem_Ioo] at hk
      exact ZMod.val_natCast_of_lt hk.2
    · intro b _
      rw [ZMod.natCast_zmod_val]
  have hrefl : ∑ k ∈ Ioo 0 q, (1 / (q - k : ℝ)) = ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) := by
    refine sum_nbij' (fun k => q - k) (fun k => q - k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [mem_Ioo] at hk ⊢; omega
    · intro k hk; simp only [mem_Ioo] at hk; omega
    · intro k hk; simp only [mem_Ioo] at hk; omega
    · intro k hk
      simp only [mem_Ioo] at hk
      rw [Nat.cast_sub hk.2.le]
  rw [hre]
  calc ∑ k ∈ Ioo 0 q, 2 / ‖stdAddChar (k : ZMod q) - 1‖
      ≤ ∑ k ∈ Ioo 0 q, (q / 2 * (1 / k + 1 / (q - k : ℝ))) := by
        refine sum_le_sum fun k hk => ?_
        simp only [mem_Ioo] at hk
        exact (two_div_norm_sub_one_le hk.1 hk.2).2
    _ = q / 2 * (∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) + ∑ k ∈ Ioo 0 q, (1 / (q - k : ℝ))) := by
        rw [← mul_sum, sum_add_distrib]
    _ = q * ∑ k ∈ Ioo 0 q, (1 / (k : ℝ)) := by
        rw [hrefl]
        ring
    _ ≤ q * (1 + Real.log q) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_le q) (Nat.cast_nonneg q)

/-! ### Primitive characters -/

/-- **Pólya–Vinogradov for primitive characters.** -/
theorem norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set τ := gaussSum χ stdAddChar
  -- `q ∑ χ v = τ ∑ₐ χ⁻¹(a) ∑_v e(-a)^v`.
  have hpow (a : ZMod q) (v : ℕ) : stdAddChar (-(a * (v : ZMod q))) = stdAddChar (-a) ^ v := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    ring_nf
  have hsum : (q : ℂ) * ∑ v ∈ Ioc 0 X, χ v =
      τ * ∑ a : ZMod q, χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v := by
    rw [mul_sum]
    simp_rw [mul_apply_eq hχ, hpow, mul_sum]
    rw [sum_comm]
  -- Only `a ≠ 0` contributes, each at most `2 / ‖e(-a) - 1‖`.
  have hterm (a : ZMod q) :
      ‖χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖ ≤
        if a = 0 then 0 else 2 / ‖stdAddChar (-a) - 1‖ := by
    split_ifs with ha
    · rw [ha, MulChar.map_zero, zero_mul, norm_zero]
    · have hb : -a ≠ 0 := neg_ne_zero.2 ha
      have hk0 : 0 < (-a).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).2 hb)
      have hne := (two_div_norm_sub_one_le hk0 (ZMod.val_lt (-a))).1
      rw [ZMod.natCast_zmod_val] at hne
      have h1 : stdAddChar (-a) ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hne; exact hne.false
      rw [norm_mul]
      calc ‖χ⁻¹ a‖ * ‖∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖
          ≤ 1 * (2 / ‖stdAddChar (-a) - 1‖) :=
            mul_le_mul ((χ⁻¹).norm_le_one a) (norm_sum_pow_le (AddChar.norm_apply _ _) h1 X)
              (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  have hneg : ∑ a : ZMod q, (if a = 0 then (0 : ℝ) else 2 / ‖stdAddChar (-a) - 1‖) =
      ∑ b ∈ univ.erase (0 : ZMod q), 2 / ‖stdAddChar b - 1‖ := by
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod q)), if_pos rfl, add_zero]
    refine sum_nbij' (fun a => -a) (fun b => -b) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro b hb; simpa using hb
    · intro a _; exact neg_neg a
    · intro b _; exact neg_neg b
    · intro a ha
      simp only [mem_erase, mem_univ, and_true] at ha
      rw [if_neg ha]
  have hmain : (q : ℝ) * ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (q * (1 + Real.log q)) := by
    have : ‖(q : ℂ) * ∑ v ∈ Ioc 0 X, χ v‖ = q * ‖∑ v ∈ Ioc 0 X, χ v‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [← this, hsum, norm_mul, norm_gaussSum_of_isPrimitive hχ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc ‖∑ a : ZMod q, χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖
        ≤ ∑ a : ZMod q, ‖χ⁻¹ a * ∑ v ∈ Ioc 0 X, stdAddChar (-a) ^ v‖ := norm_sum_le _ _
      _ ≤ ∑ a : ZMod q, (if a = 0 then (0 : ℝ) else 2 / ‖stdAddChar (-a) - 1‖) :=
          sum_le_sum fun a _ => hterm a
      _ = _ := hneg
      _ ≤ q * (1 + Real.log q) := sum_two_div_norm_sub_one_le
  have : √q * (q * (1 + Real.log q)) = q * (√q * (1 + Real.log q)) := by ring
  rw [this] at hmain
  exact le_of_mul_le_mul_left hmain hq0

/-! ### The general case -/

/-- A positive integer has at most `2 √n` divisors. -/
lemma card_divisors_le (n : ℕ) : (n.divisors.card : ℝ) ≤ 2 * √n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set A := n.divisors.filter (fun e => e * e ≤ n)
  set B := n.divisors.filter (fun e => ¬ e * e ≤ n)
  have hA : A.card ≤ Nat.sqrt n := by
    calc A.card ≤ (Icc 1 (Nat.sqrt n)).card := card_le_card fun e he => by
          simp only [A, mem_filter, Nat.mem_divisors] at he
          simp only [mem_Icc]
          exact ⟨Nat.pos_of_dvd_of_pos he.1.1 hn, Nat.le_sqrt.2 he.2⟩
      _ = Nat.sqrt n := by simp
  have hB : B.card ≤ A.card := by
    refine card_le_card_of_injOn (fun e => n / e) ?_ ?_
    · intro e he
      simp only [B, mem_coe, mem_filter, Nat.mem_divisors, not_le] at he
      simp only [A, mem_coe, mem_filter, Nat.mem_divisors]
      obtain ⟨⟨hd, hn0⟩, hlt⟩ := he
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos hd hn
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, ?_⟩
      have h1 : n / e < e := (Nat.div_lt_iff_lt_mul he0).2 hlt
      calc n / e * (n / e) ≤ n / e * e := Nat.mul_le_mul_left _ h1.le
        _ = n := Nat.div_mul_cancel hd
    · intro e₁ he₁ e₂ he₂ h
      simp only [B, mem_coe, mem_filter, Nat.mem_divisors] at he₁ he₂
      simp only at h
      rw [← Nat.div_div_self he₁.1.1 he₁.1.2, h, Nat.div_div_self he₂.1.1 he₂.1.2]
  have hcard : n.divisors.card = A.card + B.card :=
    (card_filter_add_card_filter_not (fun e => e * e ≤ n)).symm
  have hs : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
  calc (n.divisors.card : ℝ) = A.card + B.card := by exact_mod_cast hcard
    _ ≤ Nat.sqrt n + Nat.sqrt n := by
        have h1 : (A.card : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hA
        have h2 : (B.card : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hB.trans hA
        linarith
    _ ≤ 2 * √n := by linarith

/-- `∑_{e ∣ q, e ∣ v} μ(e) = [gcd(v, q) = 1]`. -/
lemma sum_moebius_filter_dvd (v : ℕ) :
    ∑ e ∈ q.divisors.filter (· ∣ v), (ArithmeticFunction.moebius e : ℂ) =
      if v.Coprime q then 1 else 0 := by
  have hq : q ≠ 0 := NeZero.ne q
  have hg : Nat.gcd v q ≠ 0 := Nat.gcd_ne_zero_right hq
  have hset : q.divisors.filter (· ∣ v) = (Nat.gcd v q).divisors := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hset]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd v q))
    ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  simp only [Nat.coprime_iff_gcd_eq_one]
  exact_mod_cast h

/-- The multiples of `e ≥ 1` in `(0, X]` are `e w` for `w ∈ (0, X / e]`. -/
lemma sum_filter_dvd_eq {e : ℕ} (he : 0 < e) (X : ℕ) (f : ℕ → ℂ) :
    ∑ v ∈ (Ioc 0 X).filter (e ∣ ·), f v = ∑ w ∈ Ioc 0 (X / e), f (e * w) := by
  refine sum_nbij' (fun v => v / e) (fun w => e * w) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    obtain ⟨⟨h0, hX⟩, hd⟩ := hv
    simp only [mem_Ioc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd h0 hd) he, Nat.div_le_div_right hX⟩
  · intro w hw
    simp only [mem_Ioc] at hw
    simp only [mem_filter, mem_Ioc]
    exact ⟨⟨Nat.mul_pos he hw.1, (Nat.le_div_iff_mul_le he).1 hw.2 |>.trans_eq' (mul_comm _ _)⟩,
      dvd_mul_right e w⟩
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    exact Nat.mul_div_cancel' hv.2
  · intro w _
    exact Nat.mul_div_cancel_left w he
  · intro v hv
    simp only [mem_filter, mem_Ioc] at hv
    rw [Nat.mul_div_cancel' hv.2]

/-- **Pólya–Vinogradov.** For a Dirichlet character `χ ≠ 1` modulo `q` and every `X`,
`‖∑_{0 < v ≤ X} χ v‖ ≤ 2 √q (1 + log q)`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  classical
  set c := χ.conductor
  have hcq : c ∣ q := χ.conductor_dvd_level
  have hq0 : q ≠ 0 := NeZero.ne q
  have hc0 : c ≠ 0 := fun h => hq0 (Nat.eq_zero_of_zero_dvd (h ▸ hcq))
  have : NeZero c := ⟨hc0⟩
  have hc1 : c ≠ 1 := fun h => hχ (eq_one_iff_conductor_eq_one.2 h)
  set χ' := χ.primitiveCharacter
  set B : ℝ := √c * (1 + Real.log c)
  have hB : 0 ≤ B := by
    have : 0 ≤ Real.log c := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc0)
    positivity
  -- On `ℕ`, `χ v = χ' v` for `v` prime to `q` and `0` otherwise.
  have happ (v : ℕ) : χ v = χ' v * if v.Coprime q then 1 else 0 := by
    split_ifs with hv
    · rw [mul_one]
      have := primitiveCharacter_apply_of_isCoprime χ (Nat.isCoprime_iff_coprime.2 hv)
      rw [Int.cast_natCast, Int.cast_natCast] at this
      exact this.symm
    · rw [mul_zero]
      exact MulChar.map_nonunit χ (by rwa [ZMod.isUnit_iff_coprime])
  -- Möbius inversion.
  have hexp : ∑ v ∈ Ioc 0 X, χ v = ∑ e ∈ q.divisors,
      (ArithmeticFunction.moebius e : ℂ) * (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w) := by
    have h1 : ∀ v ∈ Ioc 0 X, χ v = ∑ e ∈ q.divisors,
        if e ∣ v then (ArithmeticFunction.moebius e : ℂ) * χ' v else 0 := by
      intro v _
      rw [happ, ← sum_moebius_filter_dvd, sum_filter, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      split_ifs <;> ring
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun e he => ?_
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    rw [← sum_filter, sum_filter_dvd_eq he0 X (fun v => (ArithmeticFunction.moebius e : ℂ) * χ' v),
      mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    push_cast
    rw [map_mul]
  -- Only the `e` prime to `c` contribute; they divide `q / c`.
  have hterm (e : ℕ) :
      ‖(ArithmeticFunction.moebius e : ℂ) * (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w)‖ ≤
        if e.Coprime c then B else 0 := by
    split_ifs with he
    · rw [norm_mul, norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hχe : ‖χ' (e : ZMod c)‖ ≤ 1 := χ'.norm_le_one _
      have hW := norm_sum_le_of_isPrimitive (primitiveCharacter_isPrimitive χ) hc1 (X / e)
      calc ‖(ArithmeticFunction.moebius e : ℂ)‖ * (‖χ' (e : ZMod c)‖ *
            ‖∑ w ∈ Ioc 0 (X / e), χ' w‖) ≤ 1 * (1 * B) := by
            gcongr
        _ = B := by ring
    · have : χ' (e : ZMod c) = 0 := MulChar.map_nonunit χ' (by rwa [ZMod.isUnit_iff_coprime])
      rw [this, zero_mul, mul_zero, norm_zero]
  have hcount : ((q.divisors.filter (·.Coprime c)).card : ℝ) ≤ 2 * √((q / c : ℕ) : ℝ) := by
    have hsub : q.divisors.filter (·.Coprime c) ⊆ (q / c).divisors := fun e he => by
      simp only [mem_filter, Nat.mem_divisors] at he
      have hqc : q / c ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hcq)
        (Nat.pos_of_ne_zero hc0)).ne'
      exact Nat.mem_divisors.2 ⟨Nat.dvd_div_of_mul_dvd (he.2.symm.mul_dvd_of_dvd_of_dvd hcq he.1.1), hqc⟩
    have h1 : ((q.divisors.filter (·.Coprime c)).card : ℝ) ≤ ((q / c).divisors.card : ℝ) := by
      exact_mod_cast card_le_card hsub
    exact h1.trans (card_divisors_le _)
  have hsqrt : √((q / c : ℕ) : ℝ) * √c = √q := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, Nat.div_mul_cancel hcq]
  have hlog : Real.log c ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc0)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hcq)
  rw [hexp]
  calc ‖∑ e ∈ q.divisors, (ArithmeticFunction.moebius e : ℂ) *
        (χ' e * ∑ w ∈ Ioc 0 (X / e), χ' w)‖
      ≤ ∑ e ∈ q.divisors, (if e.Coprime c then B else 0) :=
        (norm_sum_le _ _).trans (sum_le_sum fun e _ => hterm e)
    _ = (q.divisors.filter (·.Coprime c)).card * B := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 * √((q / c : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right hcount hB
    _ = 2 * √q * (1 + Real.log c) := by
        simp only [B]
        rw [← hsqrt]
        ring
    _ ≤ 2 * √q * (1 + Real.log q) := by
        gcongr

/-! ### Primitive characters and Euler factors -/

section Induced

variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N)

/-- Every Dirichlet character is induced by a primitive one, its primitive character modulo the
conductor (Mathlib's `primitiveCharacter`). -/
lemma exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter ℂ M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = ξ :=
  ⟨ξ.conductor, ξ.conductor_dvd_level, ξ.primitiveCharacter, ⟨ξ.conductor_ne_zero⟩,
    ξ.primitiveCharacter_isPrimitive, ξ.changeLevel_primitiveCharacter⟩

omit [NeZero N] in
/-- Off the line `re s = 0` no Euler factor `1 - ξ(p) p^(-s)` vanishes: its second term has norm
`0` or `p^(-re s) ≠ 1`. -/
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h_re : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - ξ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun p hp h0 => ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
  have h1 : ξ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h0).symm
  have hn : ‖ξ (p : ZMod N)‖ * (p : ℝ) ^ (-s.re) = 1 := by
    have := congrArg norm h1
    rwa [norm_mul, norm_natCast_cpow_of_pos hp0, neg_re, norm_one] at this
  by_cases hu : IsUnit (p : ZMod N)
  · have hξ : ‖ξ (p : ZMod N)‖ = 1 := by
      have h := ξ.unit_norm_eq_one hu.unit
      rwa [IsUnit.unit_spec] at h
    rw [hξ, one_mul] at hn
    have hl := congrArg Real.log hn
    rw [Real.log_rpow (by linarith), Real.log_one] at hl
    have : Real.log p ≠ 0 := (Real.log_pos hp1).ne'
    exact h_re (by simpa [this] using hl)
  · rw [MulChar.map_nonunit ξ hu, norm_zero, zero_mul] at hn
    exact zero_ne_one hn

end Induced

#print axioms norm_gaussSum_of_isPrimitive
#print axioms norm_sum_le_of_isPrimitive
#print axioms polya_vinogradov
#print axioms exists_isPrimitive_changeLevel_eq
#print axioms prod_euler_factor_ne_zero

end

end AegisOmega.Twist
