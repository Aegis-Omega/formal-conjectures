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
The Euler product argument is adapted from Mathlib.NumberTheory.LSeries.Nonvanishing,
Copyright (c) 2024 Michael Stoll. All rights reserved.
Authors: Michael Stoll, David Loeffler. Apache 2.0.
The polynomial, certificate and combination of frequencies below are changed.
-/
module
public import FormalConjecturesUtil.AegisQ20.Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion

@[expose] public section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
open Complex DirichletCharacter
noncomputable section
namespace AegisOmega.Harmonic

/-- A certificate over ℚ. The positive constant even gives a strict margin. -/
theorem certificate (x : ℝ) :
    0 ≤ 32*x^6 - 48*x^4 + 52*x^3 + 116*x^2 + 55*x + 8 := by
  have h : 32*x^6 - 48*x^4 + 52*x^3 + 116*x^2 + 55*x + 8 =
      32*(x^3 - 5/4*x - 5/12)^2 + 32*(x^2 + 59/48*x + 3/11)^2 +
      157/792*(x + 84/157)^2 + 1288/170973 := by ring
  rw [h]
  positivity

private lemma re_two {z : ℂ} (hz : ‖z‖ = 1) :
    (z^2).re = 2*z.re^2-1 := by
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz] at he
  rw [sq, mul_re]
  linarith only [he]

theorem circle {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 58 + 94*z.re + 49*(z^2).re + 13*(z^3).re + (z^6).re := by
  have h₃ : (z^3).re = 4*z.re^3 - 3*z.re := by
    have he := Complex.sq_norm_sub_sq_re z
    rw [hz] at he
    rw [pow_succ, mul_re,re_two hz, sq z,mul_im]
    linear_combination 2 * z.re * he
  have h₆ := re_two (z := z^3) (by rw [norm_pow,hz,one_pow])
  rw [← pow_mul] at h₆
  rw [h₆, h₃, re_two hz]
  convert! certificate z.re using 1
  ring

private lemma power_contribution {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 58 * (-log (1 - a)).re + 94 * (-log (1 - a*z)).re +
      49 * (-log (1 - a*z^2)).re + 13 * (-log (1 - a*z^3)).re + (-log (1 - a*z^6)).re := by
  have h₀ : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg ha₀]
  have h₁ : ‖a*z‖ < 1 := by rwa [norm_mul,hz,mul_one]
  have hp (k : ℕ) : ‖a*z^k‖ < 1 := by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log h₀).mul_left 58).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log h₁).mul_left 94) |>.add
    ((hasSum_re <| hasSum_taylorSeries_neg_log (hp 2)).mul_left 49) |>.add
    ((hasSum_re <| hasSum_taylorSeries_neg_log (hp 3)).mul_left 13) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log (hp 6)) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  have hcomm (k : ℕ) : (z^k)^n = (z^n)^k := pow_right_comm z k n
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im,
    zero_mul, sub_zero, hcomm 2, hcomm 3, hcomm 6]
  convert! mul_nonneg (div_nonneg (pow_nonneg ha₀ n) (Nat.cast_nonneg n))
    (circle (z:=z^n) (by rw [norm_pow,hz,one_pow])) using 1
  ring

variable {N : ℕ}

def point (s : ℂ) (k : ℕ) : ℂ := s.re + k * I * s.im

@[simp] lemma point_zero (s : ℂ) : point s 0 = s.re := by simp [point]
@[simp] lemma point_one (s : ℂ) : point s 1 = s := by simp [point, mul_comm I, re_add_im]
@[simp] lemma re_point (s : ℂ) (k : ℕ) : (point s k).re = s.re := by simp [point]

def atom (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ) (k : ℕ) : ℝ :=
  (-log (1 - (χ^k : DirichletCharacter ℂ N) n * (n:ℂ)^(-point s k))).re

private lemma euler_contribution (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re)
    {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 58 * atom χ s n 0 + 94 * atom χ s n 1 + 49 * atom χ s n 2 +
      13 * atom χ s n 3 + atom χ s n 6 := by
  by_cases hunit : IsUnit (n : ZMod N)
  · let a : ℝ := (n : ℝ)^(-s.re)
    let z : ℂ := χ n * (n : ℂ)^(-(I*s.im))
    have ha : a < 1 := by
      unfold a
      rw [Real.rpow_neg (Nat.cast_nonneg n),inv_lt_one_iff₀]
      exact .inr <| Real.one_lt_rpow (mod_cast one_lt_two.trans_le hn) (zero_lt_one.trans hs)
    have hz : ‖z‖ = 1 := by
      unfold z
      rw [norm_mul, ← hunit.unit_spec, DirichletCharacter.unit_norm_eq_one χ hunit.unit,
        ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos (mod_cast by lia)]
      simp
    have hatom (k : ℕ) : atom χ s n k = (-log (1 - a*z^k)).re := by
      have hχ : (χ^k : DirichletCharacter ℂ N) n = χ n ^ k := by
        rcases k.eq_zero_or_pos with h | h
        · rw [h,pow_zero,pow_zero,MulChar.one_apply hunit]
        · exact χ.pow_apply' h.ne' _
      unfold atom z point a
      rw [hχ,neg_add,cpow_add _ _ (by exact_mod_cast (by omega : n ≠ 0)),← ofReal_neg,
        ofReal_cpow (Nat.cast_nonneg n) (-s.re), ofReal_natCast,
        show -((k:ℂ) * I * s.im) = (k:ℂ) * -(I*s.im) by ring, cpow_nat_mul, mul_pow,
        mul_left_comm]
    simpa only [hatom,pow_zero,pow_one,mul_one] using
      power_contribution (a:=a) (by unfold a; positivity) ha hz
  · simp [atom,MulChar.map_nonunit _ hunit]

theorem product (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ^ 58 *
      ‖LSeries (χ ·) s‖ ^ 94 *
      ‖LSeries ((χ ^ 2) ·) (point s 2)‖ ^ 49 *
      ‖LSeries ((χ ^ 3) ·) (point s 3)‖ ^ 13 *
      ‖LSeries ((χ ^ 6) ·) (point s 6)‖ := by
  have H (k : ℕ) : Summable fun p : Nat.Primes ↦
      -log (1 - (χ^k : DirichletCharacter ℂ N) p * (p : ℂ) ^ (-point s k)) :=
    summable_neg_log_one_sub_mul_prime_cpow _ (by simpa using hs)
  have HE (k : ℕ) : ‖LSeries ((χ ^ k : DirichletCharacter ℂ N) ·) (point s k)‖ =
      Real.exp (∑' p : Nat.Primes, atom χ s p k) := by
    rw [← LSeries_eulerProduct_exp_log _ (show 1 < (point s k).re by simpa using hs),
      norm_exp, re_tsum (H k)]
    rfl
  have h0 := HE 0
  have h1 := HE 1
  rw [pow_zero,point_zero] at h0
  rw [pow_one,point_one] at h1
  rw [h0,h1,HE 2,HE 3,HE 6]
  simp only [← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.exp_add, Real.one_le_exp_iff]
  have hsum (k : ℕ) : HasSum (fun p : Nat.Primes ↦ atom χ s p k)
      (∑' p : Nat.Primes, atom χ s p k) := (hasSum_re (H k).hasSum).summable.hasSum
  rw [← ((hsum 0).mul_left 58).add ((hsum 1).mul_left 94) |>.add
    ((hsum 2).mul_left 49) |>.add ((hsum 3).mul_left 13) |>.add (hsum 6) |>.tsum_eq]
  exact tsum_nonneg fun p ↦ euler_contribution χ hs p.prop.two_le

#print axioms euler_contribution
#print axioms product
#print axioms certificate
#print axioms circle
#print axioms power_contribution
end AegisOmega.Harmonic
end
