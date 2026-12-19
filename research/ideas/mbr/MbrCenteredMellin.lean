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

import MbrCenteredMean

/-!
# Absolute summability from the dyadic Chebyshev energy

The weighted series is the discrete absolute Mellin criterion, not yet
an analytic continuation of ζ'/ζ. The arithmetic residual estimate
remains a premise.
-/

namespace VortexIdeas.MbrCentered
open Finset
open VortexIdeas.MbrChebyshev (ψ)

noncomputable def mellinTerm (f : ℕ → ℝ) (σ : ℝ) (n : ℕ) : ℝ :=
  if 2 ≤ n then |f n| * (n : ℝ)^(-σ-1) else 0

theorem mellinTerm_nonneg (f : ℕ → ℝ) (σ : ℝ) (n : ℕ) :
    0 ≤ mellinTerm f σ n := by
  unfold mellinTerm
  split <;> positivity

/-- Absolute weighted mass of one shell, by Cauchy--Schwarz. -/
theorem mellin_shell_le (X : ℕ) (hX : 2 ≤ X) (f : ℕ → ℝ)
    (a B σ : ℝ) (hB : 0 ≤ B) (hσ : 0 ≤ σ+1)
    (hE : energy (window X) f 0 ≤ B^2 * ((X : ℝ)^a)^2) :
    ∑ n ∈ window X, mellinTerm f σ n ≤ B*(X : ℝ)^(a-σ-1/2) := by
  have hp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hcard : (window X).card = X := by unfold window; rw [Nat.card_Ico]; omega
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (window X) (fun n => |f n|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, nsmul_eq_mul, hcard] at hcs
  have he : (∑ n ∈ window X, (f n)^2) = energy (window X) f 0 := by simp [energy]
  rw [he] at hcs
  have hroot : Real.sqrt (energy (window X) f 0) ≤ B*(X : ℝ)^a := by
    calc
      _ ≤ Real.sqrt ((B*(X : ℝ)^a)^2) := Real.sqrt_le_sqrt (by
        rw [mul_pow]; exact hE)
      _ = _ := Real.sqrt_sq (by positivity)
  have hsum : ∑ n ∈ window X, |f n| ≤ B*(X : ℝ)^a * Real.sqrt (X : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hroot (by positivity))
    simpa only [mul_one] using hcs
  calc
    _ ≤ ∑ n ∈ window X, |f n| * (X : ℝ)^(-σ-1) := by
      refine sum_le_sum fun n hn => ?_
      have hnX : X ≤ n := (mem_Ico.mp (show n ∈ Ico X (2*X) from hn)).1
      have hn2 : 2 ≤ n := hX.trans hnX
      have hnR : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnX
      rw [mellinTerm, if_pos hn2]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hp hnR (by linarith)) (abs_nonneg _)
    _ = (∑ n ∈ window X, |f n|) * (X : ℝ)^(-σ-1) := by rw [sum_mul]
    _ ≤ (B*(X : ℝ)^a*Real.sqrt (X : ℝ))*(X : ℝ)^(-σ-1) :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = _ := by
      rw [Real.sqrt_eq_rpow]
      calc
        _ = B*((X : ℝ)^a*(X : ℝ)^((1:ℝ)/2)*(X : ℝ)^(-σ-1)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hp, ← Real.rpow_add hp]
          have h : a + (1:ℝ)/2 + (-σ-1) = a-σ-1/2 := by ring
          rw [h]

/-- Exact partition of the finite prefix [2,2^(k+1)) into dyadic shells. -/
theorem sum_dyadic_blocks (g : ℕ → ℝ) (k : ℕ) :
    ∑ n ∈ Ico 2 (2^(k+1)), g n =
      ∑ j ∈ range k, ∑ n ∈ window (2^(j+1)), g n := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    let Y : ℕ := 2^(k+1)
    have hY : 2 ≤ Y := by
      dsimp [Y]
      rw [pow_succ]
      have h : 0 < (2:ℕ)^k := by positivity
      omega
    have he : 2^((k+1)+1) = 2*Y := by dsimp [Y]; rw [pow_succ]; ring
    have hu : Ico 2 (2*Y) = Ico 2 Y ∪ window Y := by
      ext n
      simp only [window, mem_Ico, mem_union]
      omega
    have hd : Disjoint (Ico 2 Y) (window Y) := by
      refine disjoint_left.mpr ?_
      intro n h1 h2
      simp only [window, mem_Ico] at h1 h2
      omega
    rw [show k.succ+1 = (k+1)+1 by omega, he, hu, sum_union hd, sum_range_succ]
    exact congrArg (fun z : ℝ => z + ∑ n ∈ window Y, g n) ih

private theorem index_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h : 0 < (2:ℕ)^n := by positivity
    omega

private theorem sum_mellin_prefix_eq (f : ℕ → ℝ) (σ : ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ range N, mellinTerm f σ n =
      ∑ n ∈ Ico 2 N, mellinTerm f σ n := by
  have hu : range N = range 2 ∪ Ico 2 N := by
    ext n
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range 2) (Ico 2 N) := by
    refine disjoint_left.mpr ?_
    intro n h1 h2
    simp only [mem_range, mem_Ico] at h1 h2
    omega
  rw [hu, sum_union hd]
  have hz : ∑ n ∈ range 2, mellinTerm f σ n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rw [mellinTerm, if_neg (by have := mem_range.mp hn; omega)]
  rw [hz, zero_add]

/-- The actual nonnegative series converges when σ > a-1/2.
Only the dyadic L² bounds are needed. -/
theorem summable_mellinTerm_of_dyadic_energy (f : ℕ → ℝ) (a B σ : ℝ)
    (ha : (1:ℝ)/2 < a) (hB : 0 ≤ B) (hσ : a-1/2 < σ)
    (hE : ∀ j : ℕ, energy (window (2^(j+1))) f 0 ≤
      B^2 * (((↑((2:ℕ)^(j+1)) : ℝ)^a)^2)) :
    Summable (mellinTerm f σ) := by
  let p : ℝ := a-σ-1/2
  let q : ℝ := (2:ℝ)^p
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q,p]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hblock : ∀ j : ℕ, (∑ n ∈ window (2^(j+1)), mellinTerm f σ n) ≤ B*q^(j+1) := by
    intro j
    have h2 : 2 ≤ (2:ℕ)^(j+1) := by
      rw [pow_succ]
      have h : 0 < (2:ℕ)^j := by positivity
      omega
    have h := mellin_shell_le _ h2 f a B σ hB (by linarith) (hE j)
    have he : ((↑((2:ℕ)^(j+1)) : ℝ)^p) = q^(j+1) := by
      simpa [q] using dyadic_height_rpow 1 (j+1) p
    change _ ≤ B*((↑((2:ℕ)^(j+1)) : ℝ)^p) at h
    rwa [he] at h
  apply summable_of_sum_range_le (mellinTerm_nonneg f σ)
    (c := B/(1-q))
  intro N
  have hle : N ≤ (2:ℕ)^(N+1) := by
    rw [pow_succ]
    have h := index_le_two_pow N
    omega
  have h2 : 2 ≤ (2:ℕ)^(N+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^N := by positivity
    omega
  calc
    _ ≤ ∑ n ∈ range (2^(N+1)), mellinTerm f σ n :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hle)
        (fun n _ _ => mellinTerm_nonneg f σ n)
    _ = ∑ n ∈ Ico 2 (2^(N+1)), mellinTerm f σ n := sum_mellin_prefix_eq f σ _ h2
    _ = ∑ j ∈ range N, ∑ n ∈ window (2^(j+1)), mellinTerm f σ n :=
      sum_dyadic_blocks (mellinTerm f σ) N
    _ ≤ ∑ j ∈ range N, B*q^(j+1) := sum_le_sum fun j _ => hblock j
    _ ≤ ∑ j ∈ range N, B*q^j := by
      refine sum_le_sum fun j _ => ?_
      rw [pow_succ]
      nlinarith only [mul_nonneg (mul_nonneg hB (pow_nonneg hq0 j)) (sub_nonneg.mpr hq1.le)]
    _ = B*(∑ j ∈ range N, q^j) := by rw [mul_sum]
    _ ≤ B*(1/(1-q)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      apply (le_div_iff₀ (sub_pos.mpr hq1)).2
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hq0 N)
    _ = _ := by ring

/-- Conditional discrete absolute Mellin convergence for the actual
Chebyshev error. No analytic continuation or zero-free conclusion is used. -/
theorem chebError_mellin_summable_of_centered_residual (a C σ : ℝ)
    (ha0 : (1:ℝ)/2 < a) (ha : a < (3:ℝ)/2) (hC : 0 ≤ C)
    (hσ : a-1/2 < σ)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |chebError n| ≤ η*(n : ℝ))
    (hR : ∀ Y : ℕ, 0 < Y → rootVar Y (dyadicResidual ψ) ≤ C*(Y : ℝ)^a) :
    Summable (mellinTerm chebError σ) := by
  let D := (C+1)*powerRatio a/(1-powerRatio a)
  let B := Real.sqrt (D^2+(meanBaseConstant chebError a D)^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  apply summable_mellinTerm_of_dyadic_energy chebError a B σ ha0 hB hσ
  intro j
  have h := chebError_dyadic_energy_of_centered_residual a C ha0 ha hC hsub hR j
  dsimp [B]
  rw [Real.sq_sqrt (by positivity)]
  exact h

#print axioms mellin_shell_le
#print axioms sum_dyadic_blocks
#print axioms summable_mellinTerm_of_dyadic_energy
#print axioms chebError_mellin_summable_of_centered_residual

end VortexIdeas.MbrCentered
