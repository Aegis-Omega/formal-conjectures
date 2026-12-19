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

import Mathlib

/-! Finite Fourier toolkit on `ℤ/P`, written with `ω = exp(2πi/P)` (no new axioms). -/

namespace VortexIdeas.MbrFourier
open Finset Complex

noncomputable def ω (P : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / P)

lemma ω_prim {P : ℕ} (hP : 0 < P) : IsPrimitiveRoot (ω P) P :=
  Complex.isPrimitiveRoot_exp P hP.ne'

lemma norm_ω_pow {P : ℕ} (hP : 0 < P) (k : ℕ) : ‖ω P ^ k‖ = 1 := by
  rw [norm_pow, (ω_prim hP).norm'_eq_one hP.ne', one_pow]

lemma ω_pow_ne_zero {P : ℕ} (hP : 0 < P) (k : ℕ) : ω P ^ k ≠ 0 := by
  intro h; have := norm_ω_pow hP k; rw [h, norm_zero] at this; exact zero_ne_one this

/-- Discrete Fourier coefficient. -/
noncomputable def coef (P : ℕ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  (P : ℂ)⁻¹ * ∑ y ∈ range P, f y * (ω P ^ (j * y))⁻¹

lemma periodic_mod {f : ℕ → ℂ} {P : ℕ} (hf : ∀ x, f (x + P) = f x) (x : ℕ) : f x = f (x % P) := by
  conv_lhs => rw [← Nat.mod_add_div x P]
  induction x / P with
  | zero => simp
  | succ k ih => rw [show x % P + P * (k + 1) = (x % P + P * k) + P by ring, hf, ih]

lemma geom_root {P : ℕ} (_hP : 0 < P) (z : ℂ) (hz : z ^ P = 1) :
    ∑ j ∈ range P, z ^ j = if z = 1 then (P : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hz, sub_self, zero_div]

/-- **Fourier inversion** for a `P`-periodic function. -/
theorem inversion {P : ℕ} (hP : 0 < P) {f : ℕ → ℂ} (hf : ∀ x, f (x + P) = f x) (x : ℕ) :
    f x = ∑ j ∈ range P, coef P f j * ω P ^ (j * x) := by
  have hprim := ω_prim hP
  simp only [coef, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y ∈ range P, ∑ j ∈ range P, (P : ℂ)⁻¹ * (f y * (ω P ^ (j * y))⁻¹) * ω P ^ (j * x) =
      (P : ℂ)⁻¹ * f y * ∑ j ∈ range P, (ω P ^ x * (ω P ^ y)⁻¹) ^ j := by
    intro y _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm x j, mul_comm y j]; ring
  rw [Finset.sum_congr rfl hinner]
  have hzP : ∀ y, (ω P ^ x * (ω P ^ y)⁻¹) ^ P = 1 := by
    intro y
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm x P, mul_comm y P, pow_mul, pow_mul,
      hprim.pow_eq_one]; simp
  have hz1 : ∀ y ∈ range P, (ω P ^ x * (ω P ^ y)⁻¹ = 1 ↔ y = x % P) := by
    intro y hy
    rw [mul_inv_eq_one₀ (ω_pow_ne_zero hP y), ← pow_mod_orderOf (ω P) x, ← hprim.eq_orderOf]
    constructor
    · intro h; exact (hprim.pow_inj (Nat.mod_lt x hP) (mem_range.1 hy) h).symm
    · intro h; rw [h]
  simp_rw [fun y => geom_root hP _ (hzP y)]
  rw [Finset.sum_congr rfl fun y hy => by rw [if_congr (hz1 y hy) rfl rfl]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_range, Nat.mod_lt x hP, if_true]
  rw [← periodic_mod hf x]
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  field_simp

/-- Geometric sums of a unimodular `z ≠ 1`. -/
lemma norm_geom_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (T : ℕ) :
    ‖∑ t ∈ range T, z ^ t‖ ≤ 2 / ‖z - 1‖ := by
  rw [geom_sum_eq h1, norm_div]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  refine div_le_div_of_nonneg_right ?_ hpos.le
  calc ‖z ^ T - 1‖ ≤ ‖z ^ T‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num

/-- **Chord bound** `‖ω^k - 1‖ ≥ 4·min(k, P-k)/P` for `0 < k < P`. -/
lemma chord {P k : ℕ} (hk : 0 < k) (hkP : k < P) :
    4 * (min k (P - k) : ℕ) / (P : ℝ) ≤ ‖ω P ^ k - 1‖ := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (hk.trans hkP)
  have hpow : ω P ^ k = Complex.exp (I * ((2 * Real.pi * k / P : ℝ) : ℂ)) := by
    rw [ω, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  set x : ℝ := 2 * Real.pi * k / P / 2
  have hx : x = Real.pi * k / P := by simp only [x]; ring
  have hsym : Real.sin x = Real.sin (Real.pi * (P - k : ℕ) / P) := by
    rw [hx, Nat.cast_sub hkP.le, ← Real.sin_pi_sub]; congr 1; field_simp
  have hpi := Real.pi_pos
  rcases le_total k (P - k) with hle | hle
  · rw [min_eq_left hle]
    have h0 : 0 ≤ x := by rw [hx]; positivity
    have h1 : x ≤ Real.pi / 2 := by
      rw [hx, div_le_div_iff₀ hP (by norm_num : (0:ℝ) < 2)]
      have : (2 * k : ℝ) ≤ P := by exact_mod_cast (by omega : 2 * k ≤ P)
      nlinarith
    have hs := Real.mul_le_sin h0 h1
    rw [abs_of_nonneg (by linarith [show 0 ≤ 2 / Real.pi * x by positivity])]
    rw [hx] at hs ⊢
    have : 2 / Real.pi * (Real.pi * k / P) = 2 * k / P := by field_simp
    rw [this] at hs
    rw [show 4 * ((k : ℕ) : ℝ) / P = 2 * (2 * k / P) by ring]
    linarith
  · rw [min_eq_right hle, hsym]
    set m := P - k
    have hm : (m : ℝ) = P - k := by simp only [m]; rw [Nat.cast_sub hkP.le]
    have h0 : 0 ≤ Real.pi * m / P := by positivity
    have h1 : Real.pi * m / P ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hP (by norm_num : (0:ℝ) < 2)]
      have : (2 * m : ℝ) ≤ P := by exact_mod_cast (by omega : 2 * m ≤ P)
      nlinarith
    have hs := Real.mul_le_sin h0 h1
    have : 2 / Real.pi * (Real.pi * m / P) = 2 * m / P := by field_simp
    rw [this] at hs
    rw [abs_of_nonneg (by linarith [show 0 ≤ 2 * (m : ℝ) / P by positivity])]
    rw [show 4 * (m : ℝ) / P = 2 * (2 * m / P) by ring]
    linarith

/-- Shift rule for the DFT of a `P`-periodic function. -/
lemma coef_diff {P : ℕ} (hP : 0 < P) {f : ℕ → ℂ} (hf : ∀ x, f (x + P) = f x) (j : ℕ) :
    ∑ y ∈ range P, (f (y + 1) - f y) * (ω P ^ (j * y))⁻¹ = (ω P ^ j - 1) * (P * coef P f j) := by
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  set g : ℕ → ℂ := fun y => f y * (ω P ^ (j * y))⁻¹
  have hg : ∀ y, f (y + 1) * (ω P ^ (j * y))⁻¹ = ω P ^ j * g (y + 1) := by
    intro y; simp only [g]
    rw [show j * (y + 1) = j * y + j by ring, pow_add, mul_inv]
    field_simp [ω_pow_ne_zero hP j, ω_pow_ne_zero hP (j * y)]
  have hgP : g P = g 0 := by
    simp only [g]
    rw [show P = 0 + P by ring, hf 0, zero_add, mul_comm j P, pow_mul,
      (ω_prim hP).pow_eq_one]; simp
  have hshift : ∑ y ∈ range P, g (y + 1) = ∑ y ∈ range P, g y := by
    have h1 := Finset.sum_range_succ' g P
    have h2 := Finset.sum_range_succ g P
    rw [hgP] at h2
    linear_combination h2 - h1
  have hc : (P : ℂ) * coef P f j = ∑ y ∈ range P, g y := by
    simp only [coef, g]; field_simp
  rw [hc]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun y _ => hg y, ← Finset.mul_sum, hshift]
  ring

/-- First-order coefficient bound for a periodic function with steps of size `≤ 1`. -/
lemma norm_coef_le {P : ℕ} (hP : 0 < P) {f : ℕ → ℂ} (hf : ∀ x, f (x + P) = f x)
    (hstep : ∀ y, ‖f (y + 1) - f y‖ ≤ 1) {j : ℕ} (hj : ω P ^ j ≠ 1) :
    ‖coef P f j‖ ≤ 1 / ‖ω P ^ j - 1‖ := by
  have hpos : 0 < ‖ω P ^ j - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hj)
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hb : ‖∑ y ∈ range P, (f (y + 1) - f y) * (ω P ^ (j * y))⁻¹‖ ≤ P := by
    calc _ ≤ ∑ y ∈ range P, ‖(f (y + 1) - f y) * (ω P ^ (j * y))⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _y ∈ range P, (1 : ℝ) := Finset.sum_le_sum fun y _ => by
          rw [norm_mul, norm_inv, norm_ω_pow hP, inv_one, mul_one]; exact hstep y
      _ = P := by simp
  rw [coef_diff hP hf j, norm_mul, norm_mul, Complex.norm_natCast] at hb
  rw [le_div_iff₀ hpos]
  have : ‖ω P ^ j - 1‖ * ‖coef P f j‖ ≤ 1 := by
    have h := hb
    rw [show ‖ω P ^ j - 1‖ * ((P : ℝ) * ‖coef P f j‖) = P * (‖ω P ^ j - 1‖ * ‖coef P f j‖) by ring] at h
    by_contra hc; push Not at hc; nlinarith
  linarith [mul_comm ‖coef P f j‖ ‖ω P ^ j - 1‖]

/-- Weight `F(z) = 2/‖z-1‖` off `z = 1`. -/
noncomputable def F (z : ℂ) : ℝ := if z = 1 then 0 else 2 / ‖z - 1‖

lemma F_nonneg (z : ℂ) : 0 ≤ F z := by unfold F; split_ifs <;> positivity

lemma inv_min_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (1 : ℝ) / (min a b : ℕ) ≤ 1 / a + 1 / b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; have : (0:ℝ) ≤ 1 / b := by positivity
    linarith
  · rw [min_eq_right h]; have : (0:ℝ) ≤ 1 / a := by positivity
    linarith

lemma sum_Ioo_reflect (Q : ℕ) :
    ∑ y ∈ Ioo 0 Q, (1 : ℝ) / ((Q - y : ℕ) : ℝ) = ∑ y ∈ Ioo 0 Q, (1 : ℝ) / (y : ℝ) := by
  refine Finset.sum_nbij' (fun y => Q - y) (fun y => Q - y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_Ioo] at hy ⊢; omega
  · intro y hy; simp only [Finset.mem_Ioo] at hy ⊢; omega
  · intro y hy; simp only [Finset.mem_Ioo] at hy; omega
  · intro y hy; simp only [Finset.mem_Ioo] at hy; omega
  · intro y _; rfl

lemma sum_Ioo_inv_le (Q : ℕ) : ∑ y ∈ Ioo 0 Q, (1 : ℝ) / (y : ℝ) ≤ 1 + Real.log Q := by
  calc _ ≤ ∑ y ∈ Icc 1 Q, (1 : ℝ) / (y : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
          simp only [mem_Ioo, mem_Icc] at hy ⊢; omega) fun y _ _ => by positivity
    _ = (harmonic Q : ℝ) := by
        simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log Q := harmonic_le_one_add_log Q

/-- **Root-of-unity sum**: `∑_{y<Q} F(ω_Q^y) ≤ Q(1 + log Q)`. -/
theorem sum_F_roots {Q : ℕ} (hQ : 0 < Q) :
    ∑ y ∈ range Q, F (ω Q ^ y) ≤ Q * (1 + Real.log Q) := by
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsplit : ∑ y ∈ range Q, F (ω Q ^ y) = ∑ y ∈ Ioo 0 Q, F (ω Q ^ y) := by
    have hr : range Q = insert 0 (Ioo 0 Q) := by
      ext y; simp only [mem_range, mem_insert, mem_Ioo]; omega
    rw [hr, Finset.sum_insert (by simp)]
    simp [F]
  rw [hsplit]
  have hpt : ∀ y ∈ Ioo 0 Q, F (ω Q ^ y) ≤ (Q / 2 : ℝ) * (1 / y + 1 / ((Q - y : ℕ) : ℝ)) := by
    intro y hy
    have hy0 := (mem_Ioo.1 hy).1; have hyQ := (mem_Ioo.1 hy).2
    have hc := chord hy0 hyQ
    have hm : 0 < min y (Q - y) := lt_min hy0 (by omega)
    have hmr : (0 : ℝ) < (min y (Q - y) : ℕ) := by exact_mod_cast hm
    have hne : ω Q ^ y ≠ 1 := by
      intro h; have := (ω_prim hQ).pow_eq_one_iff_dvd y |>.1 h
      exact absurd (Nat.le_of_dvd hy0 this) (by omega)
    have hpos : 0 < ‖ω Q ^ y - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    rw [F, if_neg hne]
    calc 2 / ‖ω Q ^ y - 1‖ ≤ 2 / (4 * (min y (Q - y) : ℕ) / (Q : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hc
      _ = (Q / 2 : ℝ) * (1 / (min y (Q - y) : ℕ)) := by field_simp; ring
      _ ≤ (Q / 2 : ℝ) * (1 / y + 1 / ((Q - y : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_min_le hy0 (by omega)) (by positivity)
  calc _ ≤ ∑ y ∈ Ioo 0 Q, (Q / 2 : ℝ) * (1 / y + 1 / ((Q - y : ℕ) : ℝ)) := Finset.sum_le_sum hpt
    _ = Q * ∑ y ∈ Ioo 0 Q, (1 : ℝ) / y := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_Ioo_reflect]; ring
    _ ≤ Q * (1 + Real.log Q) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_le Q) hQr.le

/-- Any primitive `Q`-th root sees the same multiset of powers as `ω_Q`. -/
lemma sum_prim_eq {Q : ℕ} (hQ : 0 < Q) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q) (G : ℂ → ℝ) :
    ∑ f ∈ range Q, G (ζ ^ f) = ∑ y ∈ range Q, G (ω Q ^ y) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have hω := ω_prim hQ
  have hex : ∀ f, ∃ y < Q, ω Q ^ y = ζ ^ f := fun f =>
    hω.eq_pow_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  refine Finset.sum_bij (fun f _ => Classical.choose (hex f)) (fun f _ => mem_range.2
    (Classical.choose_spec (hex f)).1) ?_ ?_ ?_
  · intro a ha b hb hab
    have h1 := (Classical.choose_spec (hex a)).2
    have h2 := (Classical.choose_spec (hex b)).2
    rw [hab] at h1
    exact hζ.pow_inj (mem_range.1 ha) (mem_range.1 hb) (h1.symm.trans h2)
  · intro y hy
    obtain ⟨f, hf, hfe⟩ := hζ.eq_pow_of_pow_eq_one (ξ := ω Q ^ y)
      (by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
    refine ⟨f, mem_range.2 hf, ?_⟩
    exact hω.pow_inj (Classical.choose_spec (hex f)).1 (mem_range.1 hy)
      ((Classical.choose_spec (hex f)).2.trans hfe)
  · intro f _; rw [(Classical.choose_spec (hex f)).2]

/-- Window sums of a nonnegative `Q`-periodic sequence. -/
lemma window_periodic {Q : ℕ} (hQ : 0 < Q) {g : ℕ → ℝ} (hg0 : ∀ x, 0 ≤ g x)
    (hg : ∀ x, g (x + Q) = g x) (a R : ℕ) :
    ∑ e ∈ range R, g (a + e) ≤ ((R : ℝ) / Q + 1) * ∑ f ∈ range Q, g f := by
  have hshift : ∀ b, ∑ e ∈ range Q, g (b + e) = ∑ f ∈ range Q, g f := by
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      have h1 := Finset.sum_range_succ' (fun e => g (b + e)) Q
      have h2 := Finset.sum_range_succ (fun e => g (b + e)) Q
      simp only [hg] at h2
      simp only [add_zero] at h1
      rw [← ih]
      have : ∑ e ∈ range Q, g (b + 1 + e) = ∑ e ∈ range Q, g (b + (e + 1)) :=
        Finset.sum_congr rfl fun e _ => by rw [add_assoc, add_comm 1 e]
      rw [this]; linarith
  set m := R / Q + 1
  have hRm : R ≤ Q * m := by
    have := Nat.lt_mul_div_succ R hQ; simp only [m]; omega
  have hfull : ∀ k, ∑ e ∈ range (Q * k), g (a + e) = k * ∑ f ∈ range Q, g f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show Q * (k + 1) = Q * k + Q by ring, Finset.sum_range_add, ih]
      simp_rw [← add_assoc]; rw [hshift]; push_cast; ring
  have hS0 : 0 ≤ ∑ f ∈ range Q, g f := Finset.sum_nonneg fun f _ => hg0 f
  have hm : (m : ℝ) ≤ (R : ℝ) / Q + 1 := by
    simp only [m]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := R) (n := Q); linarith
  calc _ ≤ ∑ e ∈ range (Q * m), g (a + e) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hRm) fun e _ _ => hg0 _
    _ = m * ∑ f ∈ range Q, g f := hfull m
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hS0

end VortexIdeas.MbrFourier
