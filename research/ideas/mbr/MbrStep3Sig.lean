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
import VortexMobiusResonanceV1

namespace VortexIdeas.MobiusResonanceV1
open Finset

/-- Partial sums of the square wave: the triangle wave `σ_d(x) = ∑_{n<x} r_d(n)`. -/
def sig (d x : ℕ) : ℤ := ∑ n ∈ range x, r d n

def tri (d x : ℕ) : ℤ := if Even (x / d) then ((x % d : ℕ) : ℤ) else d - ((x % d : ℕ) : ℤ)

lemma sig_succ (d x : ℕ) : sig d (x + 1) = sig d x + r d x := by
  simp [sig, sum_range_succ]

lemma sig_eq_tri {d : ℕ} (hd : 0 < d) (x : ℕ) : sig d x = tri d x := by
  induction x with
  | zero => simp [sig, tri]
  | succ x ih =>
    rw [sig_succ, ih]
    unfold tri r
    have hs := Nat.mod_lt x hd
    have hx := Nat.div_add_mod x d
    set q := x / d with hq
    set s := x % d with hs'
    rcases Nat.lt_or_ge (s + 1) d with h | h
    · have h1 : (x + 1) / d = q := by
        rw [← hx, show d * q + s + 1 = (s + 1) + d * q by ring, Nat.add_mul_div_left _ _ hd,
          Nat.div_eq_of_lt h, zero_add]
      have h2 : (x + 1) % d = s + 1 := by
        rw [← hx, show d * q + s + 1 = (s + 1) + d * q by ring, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h]
      rw [h1, h2]
      rcases Nat.even_or_odd q with he | ho
      · simp [he, he.neg_one_pow]
      · simp [Nat.not_even_iff_odd.2 ho, ho.neg_one_pow]; ring
    · have hsd : s + 1 = d := by omega
      have h1 : (x + 1) / d = q + 1 := by
        rw [← hx, show d * q + s + 1 = d * (q + 1) by rw [mul_add, mul_one, add_assoc, hsd],
          Nat.mul_div_cancel_left _ hd]
      have h2 : (x + 1) % d = 0 := by
        rw [← hx, show d * q + s + 1 = d * (q + 1) by rw [mul_add, mul_one, add_assoc, hsd],
          Nat.mul_mod_right]
      rw [h1, h2]
      have hsd' : ((s : ℕ) : ℤ) = d - 1 := by omega
      rcases Nat.even_or_odd q with he | ho
      · have : ¬ Even (q + 1) := by rw [Nat.not_even_iff_odd]; exact he.add_one
        simp [he, this, he.neg_one_pow, hsd']
      · have : Even (q + 1) := ho.add_one
        simp [Nat.not_even_iff_odd.2 ho, this, ho.neg_one_pow, hsd']

lemma sig_nonneg {d : ℕ} (hd : 0 < d) (x : ℕ) : 0 ≤ sig d x := by
  rw [sig_eq_tri hd]; unfold tri
  have := Nat.mod_lt x hd
  split_ifs <;> omega

lemma sig_le {d : ℕ} (hd : 0 < d) (x : ℕ) : sig d x ≤ d := by
  rw [sig_eq_tri hd]; unfold tri
  have := Nat.mod_lt x hd
  split_ifs <;> omega

lemma sig_add_d {d : ℕ} (hd : 0 < d) (x : ℕ) : sig d (x + d) = d - sig d x := by
  rw [sig_eq_tri hd, sig_eq_tri hd]; unfold tri
  rw [Nat.add_div_right _ hd, Nat.add_mod_right]
  rcases Nat.even_or_odd (x / d) with he | ho
  · have : ¬ Even (x / d + 1) := by rw [Nat.not_even_iff_odd]; exact he.add_one
    simp [he, this]
  · simp [Nat.not_even_iff_odd.2 ho, ho.add_one]

lemma sig_add_mul_d {d : ℕ} (hd : 0 < d) (x t : ℕ) :
    sig d (x + t * d) = if Even t then sig d x else d - sig d x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show x + (t + 1) * d = (x + t * d) + d by ring, sig_add_d hd, ih]
    rcases Nat.even_or_odd t with he | ho
    · have : ¬ Even (t + 1) := by rw [Nat.not_even_iff_odd]; exact he.add_one
      simp [he, this]
    · simp [Nat.not_even_iff_odd.2 ho, ho.add_one]

/-- `(-1)^t σ_d(te) = σ_d(t(d+e)) - d·(t mod 2)`. -/
lemma neg_one_pow_sig {d : ℕ} (hd : 0 < d) (e t : ℕ) :
    (-1 : ℤ) ^ t * sig d (t * e) = sig d (t * (d + e)) - d * ((t % 2 : ℕ) : ℤ) := by
  rw [show t * (d + e) = t * e + t * d by ring, sig_add_mul_d hd]
  rcases Nat.even_or_odd t with he | ho
  · simp [he, he.neg_one_pow, Nat.even_iff.1 he]
  · simp [Nat.not_even_iff_odd.2 ho, ho.neg_one_pow, Nat.odd_iff.1 ho]

/-- One block of length `≤ e`: `r_e` is constant `(-1)^T` there. -/
lemma block_sum (d e T ρ : ℕ) (hρ : ρ ≤ e) :
    ∑ i ∈ range ρ, r d (T * e + i) * r e (T * e + i) =
      (-1) ^ T * (sig d (T * e + ρ) - sig d (T * e)) := by
  have hre : ∀ i ∈ range ρ, r e (T * e + i) = (-1) ^ T := by
    intro i hi
    have hi' : i < e := (mem_range.1 hi).trans_le hρ
    unfold r
    rw [show T * e + i = i + e * T by ring, Nat.add_mul_div_left _ _ (by omega : 0 < e),
      Nat.div_eq_of_lt hi', zero_add]
  rw [Finset.sum_congr rfl fun i hi => by rw [hre i hi], ← Finset.sum_mul, sig, sig,
    Finset.sum_range_add, add_sub_cancel_left, mul_comm]

def S (d e M : ℕ) : ℤ := ∑ n ∈ range M, r d n * r e n

lemma S_blocks (d e T : ℕ) :
    S d e (T * e) = ∑ t ∈ range T, (-1) ^ t * (sig d ((t + 1) * e) - sig d (t * e)) := by
  induction T with
  | zero => simp [S]
  | succ T ih =>
    rw [S, show (T + 1) * e = T * e + e by ring, Finset.sum_range_add, ← S, ih,
      block_sum d e T e le_rfl, sum_range_succ, show T * e + e = (T + 1) * e by ring]

lemma alt_telescope (d e T : ℕ) :
    ∑ t ∈ range T, (-1 : ℤ) ^ t * (sig d ((t + 1) * e) - sig d (t * e)) =
      -2 * ∑ t ∈ range T, (-1) ^ t * sig d (t * e) - (-1) ^ T * sig d (T * e) := by
  induction T with
  | zero => simp [sig]
  | succ T ih => rw [sum_range_succ, ih, sum_range_succ, pow_succ]; ring

/-- **Steps 1–2 (exact)**: `S(Te) = -2∑_{t<T} σ_d(t(d+e)) + 2d·∑_{t<T}(t mod 2) - (-1)^T σ_d(Te)`. -/
lemma S_mul_e {d : ℕ} (hd : 0 < d) (e T : ℕ) :
    S d e (T * e) = -2 * ∑ t ∈ range T, sig d (t * (d + e)) +
      2 * d * ∑ t ∈ range T, ((t % 2 : ℕ) : ℤ) - (-1) ^ T * sig d (T * e) := by
  rw [S_blocks, alt_telescope, Finset.sum_congr rfl fun t _ => neg_one_pow_sig hd e t,
    Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

lemma two_sum_mod_two (T : ℕ) :
    2 * ∑ t ∈ range T, ((t % 2 : ℕ) : ℤ) = T - ((T % 2 : ℕ) : ℤ) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, mul_add, ih]
    rcases Nat.even_or_odd T with he | ho
    · rw [Nat.even_iff.1 he, Nat.succ_mod_two_eq_one_iff.2 (Nat.even_iff.1 he)]; push_cast; ring
    · rw [Nat.odd_iff.1 ho, Nat.succ_mod_two_eq_zero_iff.2 (Nat.odd_iff.1 ho)]; push_cast; ring

/-- Mean-zero triangle wave `h_d = σ_d - d/2`. -/
noncomputable def hw (d x : ℕ) : ℝ := (sig d x : ℝ) - d / 2

/-- **Steps 1–2 with error**: for `ρ ≤ e`,
`|S_{de}(Te+ρ) + 2∑_{t<T} h_d(t(d+e))| ≤ 3d`. -/
theorem S_approx {d : ℕ} (hd : 0 < d) (e T ρ : ℕ) (hρ : ρ ≤ e) :
    |(S d e (T * e + ρ) : ℝ) + 2 * ∑ t ∈ range T, hw d (t * (d + e))| ≤ 3 * d := by
  have hsplit : S d e (T * e + ρ) = S d e (T * e) +
      (-1) ^ T * (sig d (T * e + ρ) - sig d (T * e)) := by
    rw [S, Finset.sum_range_add, ← S, block_sum d e T ρ hρ]
  have hmod := two_sum_mod_two T
  have hint : S d e (T * e + ρ) + 2 * ∑ t ∈ range T, sig d (t * (d + e)) - T * d =
      -(d : ℤ) * ((T % 2 : ℕ) : ℤ) - (-1) ^ T * sig d (T * e) +
        (-1) ^ T * (sig d (T * e + ρ) - sig d (T * e)) := by
    rw [hsplit, S_mul_e hd]
    linear_combination (d : ℤ) * hmod
  have key : (S d e (T * e + ρ) : ℝ) + 2 * ∑ t ∈ range T, hw d (t * (d + e)) =
      ((-(d : ℤ) * ((T % 2 : ℕ) : ℤ) - (-1) ^ T * sig d (T * e) +
        (-1) ^ T * (sig d (T * e + ρ) - sig d (T * e)) : ℤ) : ℝ) := by
    rw [← hint]
    simp only [hw, Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  rw [key]
  push_cast
  have hp : |(-1 : ℝ) ^ T| = 1 := by simp
  have b1 : |-(d : ℝ) * ((T % 2 : ℕ) : ℝ)| ≤ d := by
    have h2 : T % 2 ≤ 1 := by omega
    have : ((T % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h2
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ d),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ((T % 2 : ℕ) : ℝ))]
    nlinarith [(by positivity : (0:ℝ) ≤ d)]
  have s0 := sig_nonneg hd (T * e); have s1 := sig_le hd (T * e)
  have s2 := sig_nonneg hd (T * e + ρ); have s3 := sig_le hd (T * e + ρ)
  have b2 : |(-1 : ℝ) ^ T * (sig d (T * e) : ℝ)| ≤ d := by
    rw [abs_mul, hp, one_mul, abs_le]; constructor <;> [linarith [(by exact_mod_cast s0 : (0:ℝ) ≤ sig d (T * e))]; exact_mod_cast s1]
  have b3 : |(-1 : ℝ) ^ T * ((sig d (T * e + ρ) : ℝ) - sig d (T * e))| ≤ d := by
    rw [abs_mul, hp, one_mul, abs_le]
    have a0 : (0:ℝ) ≤ sig d (T * e) := by exact_mod_cast s0
    have a1 : (sig d (T * e) : ℝ) ≤ d := by exact_mod_cast s1
    have a2 : (0:ℝ) ≤ sig d (T * e + ρ) := by exact_mod_cast s2
    have a3 : (sig d (T * e + ρ) : ℝ) ≤ d := by exact_mod_cast s3
    constructor <;> linarith
  calc _ ≤ |-(d : ℝ) * ((T % 2 : ℕ) : ℝ) - (-1) ^ T * (sig d (T * e) : ℝ)| +
        |(-1 : ℝ) ^ T * ((sig d (T * e + ρ) : ℝ) - sig d (T * e))| := abs_add_le _ _
    _ ≤ (|-(d : ℝ) * ((T % 2 : ℕ) : ℝ)| + |(-1 : ℝ) ^ T * (sig d (T * e) : ℝ)|) + d :=
        add_le_add (abs_sub _ _) b3
    _ ≤ 3 * d := by linarith

end VortexIdeas.MobiusResonanceV1
