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

import MbrChebyshev

/-!
# MBR: remove the window constant and invert the dyadic residual in L2

The centered detector is exactly a constant-free Chebyshev residual.
The backward dyadic estimate and overlapping-window mean estimate hold for
arbitrary real sequences. No arithmetic bound or RH claim is made.
-/

namespace VortexIdeas.MbrCentered
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open VortexIdeas.MbrChebyshev (ψ mbr_mu_log_chebyshev)
open VortexIdeas.MobiusResonanceV1 (r)

noncomputable def mean (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ s, f n) / (s.card : ℝ)

noncomputable def energy (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) : ℝ :=
  ∑ n ∈ s, (f n - c) ^ 2

noncomputable def variance (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  energy s f (mean s f)

def window (X : ℕ) : Finset ℕ := Ico X (2 * X)

noncomputable def dyadicResidual (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  f n - 2 * f (n / 2)

theorem energy_nonneg (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    0 ≤ energy s f c := by
  unfold energy
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem variance_nonneg (s : Finset ℕ) (f : ℕ → ℝ) :
    0 ≤ variance s f := energy_nonneg _ _ _

theorem centered_sum_zero (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ s, (f n - mean s f) = 0 := by
  by_cases hc : s.card = 0
  · have he : s = ∅ := card_eq_zero.mp hc
    subst s
    simp
  · have hcR : (s.card : ℝ) ≠ 0 := by exact_mod_cast hc
    unfold mean
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp [hcR] <;> ring

/-- Exact least-squares decomposition, valid also for the empty window. -/
theorem energy_decompose (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    energy s f c = variance s f + (s.card : ℝ) * (mean s f - c) ^ 2 := by
  change (∑ n ∈ s, (f n - c)^2) =
    (∑ n ∈ s, (f n - mean s f)^2) + (s.card : ℝ) * (mean s f - c)^2
  calc
    _ = ∑ n ∈ s, ((f n - mean s f)^2 +
        2 * (mean s f - c) * (f n - mean s f) + (mean s f - c)^2) := by
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, centered_sum_zero,
        sum_const, nsmul_eq_mul]
      ring

theorem variance_le_energy (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    variance s f ≤ energy s f c := by
  rw [energy_decompose]
  exact le_add_of_nonneg_right (by positivity)

theorem mean_affine (s : Finset ℕ) (f : ℕ → ℝ) (a b : ℝ) (hs : s.Nonempty) :
    mean s (fun n => a * f n + b) = a * mean s f + b := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_ne_zero.mpr hs)
  unfold mean
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp [hc] <;> ring

theorem variance_affine (s : Finset ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    variance s (fun n => a * f n + b) = a^2 * variance s f := by
  by_cases hs : s.Nonempty
  · unfold variance
    rw [mean_affine s f a b hs]
    unfold energy
    calc
      _ = ∑ n ∈ s, a^2 * (f n - mean s f)^2 := by
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [mul_sum]
  · have he : s = ∅ := not_nonempty_iff_eq_empty.mp hs
    subst s
    simp [variance, energy]

theorem variance_congr_on (s : Finset ℕ) (f g : ℕ → ℝ)
    (h : ∀ n ∈ s, f n = g n) :
    variance s f = variance s g := by
  have hm : mean s f = mean s g := by
    unfold mean
    rw [sum_congr rfl h]
  unfold variance energy
  rw [hm]
  exact sum_congr rfl fun n hn => by rw [h n hn]

noncomputable def fullDetector (N n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d * (r d n : ℝ)

/-- All dependence on the cutoff constant C_N disappears exactly.
This does not assume any estimate for the summatory function of μ log. -/
theorem fullDetector_variance_eq (X N : ℕ) (hN : 2 * X ≤ N) :
    variance (window X) (fullDetector N) =
      4 * variance (window X) (dyadicResidual ψ) := by
  let C : ℝ := ∑ d ∈ Ioc 0 N, (μ d : ℝ) * Real.log d
  calc
    _ = variance (window X) (fun n => 2 * dyadicResidual ψ n + C) := by
      apply variance_congr_on
      intro n hn
      have hn' : n ≤ N := by
        have hh := (mem_Ico.mp (show n ∈ Ico X (2 * X) from hn)).2
        omega
      unfold fullDetector dyadicResidual
      rw [mbr_mu_log_chebyshev hn']
      dsimp [C]
      ring
    _ = _ := by rw [variance_affine]; norm_num

noncomputable def chebError (n : ℕ) : ℝ := ψ n - (n : ℝ)

theorem dyadicResidual_chebError (n : ℕ) :
    dyadicResidual ψ n = dyadicResidual chebError n + ((n % 2 : ℕ) : ℝ) := by
  have hn : ((n % 2 : ℕ) : ℝ) + 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast (Nat.mod_add_div n 2)
  unfold dyadicResidual chebError
  linarith

/-- Overlapping windows constrain their independent optimal constants. -/
theorem mean_gap_sq_le (s t : Finset ℕ) (f : ℕ → ℝ) :
    ((s ∩ t).card : ℝ) * (mean s f - mean t f)^2 ≤
      2 * variance s f + 2 * variance t f := by
  calc
    _ = ∑ n ∈ s ∩ t, (mean s f - mean t f)^2 := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s ∩ t, (2 * (f n - mean s f)^2 + 2 * (f n - mean t f)^2) := by
      refine sum_le_sum fun n _ => ?_
      nlinarith [sq_nonneg ((f n - mean s f) + (f n - mean t f))]
    _ = 2 * (∑ n ∈ s ∩ t, (f n - mean s f)^2) +
        2 * (∑ n ∈ s ∩ t, (f n - mean t f)^2) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ _ := by
      unfold variance energy
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => sq_nonneg _) (by norm_num))
        (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _) (by norm_num))

private theorem sum_range_pairs (g : ℕ → ℝ) (a N : ℕ) :
    (∑ i ∈ range (2 * N), g (a + i)) =
      ∑ i ∈ range N, (g (a + 2 * i) + g (a + 2 * i + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, sum_range_succ,
      sum_range_succ, ih, sum_range_succ]
    rw [show a + (2 * N + 1) = a + 2 * N + 1 by omega]
    ring

/-- Exact duplication of every point when passing to the next dyadic window. -/
theorem window_pair_pullback (X : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ window (2 * X), g (n / 2) = 2 * ∑ n ∈ window X, g n := by
  unfold window
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range,
    show 2 * (2 * X) - 2 * X = 2 * X by omega,
    show 2 * X - X = X by omega]
  rw [sum_range_pairs (fun n => g (n / 2)) (2 * X) X, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (2 * X + 2 * i) / 2 = X + i by omega,
    show (2 * X + 2 * i + 1) / 2 = X + i by omega]
  ring

/-- The exact L2 pullback energy for f - R_f = 2 f(n/2). -/
theorem dyadic_difference_energy (X : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    (∑ n ∈ window (2 * X), ((f n - a) - (dyadicResidual f n - b))^2) =
      8 * energy (window X) f ((a - b) / 2) := by
  calc
    _ = ∑ n ∈ window (2 * X), 4 * (f (n / 2) - (a - b) / 2)^2 := by
      refine sum_congr rfl fun n _ => ?_
      unfold dyadicResidual
      ring
    _ = _ := by
      rw [← mul_sum, window_pair_pullback X (fun n => (f n - (a - b) / 2)^2)]
      unfold energy
      ring

/-- Squared triangle bound with the sharp cross term. -/
theorem difference_energy_le (s : Finset ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    (∑ n ∈ s, ((f n - a) - (g n - b))^2) ≤
      (Real.sqrt (energy s f a) + Real.sqrt (energy s g b))^2 := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt s (fun n => f n - a) (fun n => -(g n - b))
  have he : (∑ n ∈ s, (-(g n - b))^2) = energy s g b := by
    unfold energy
    simp only [neg_sq]
  rw [he] at hcs
  change (∑ n ∈ s, (f n - a) * -(g n - b)) ≤
    Real.sqrt (energy s f a) * Real.sqrt (energy s g b) at hcs
  have hx := Real.sq_sqrt (energy_nonneg s f a)
  have hy := Real.sq_sqrt (energy_nonneg s g b)
  calc
    _ = energy s f a + energy s g b + 2 * ∑ n ∈ s, (f n - a) * -(g n - b) := by
      unfold energy
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by nlinarith only [hx, hy, hcs]

/-- Backward dyadic contraction for the centered L2 norm. -/
theorem dyadic_variance_root_le (X : ℕ) (f : ℕ → ℝ) :
    Real.sqrt (variance (window X) f) ≤
      (Real.sqrt (variance (window (2 * X)) f) +
        Real.sqrt (variance (window (2 * X)) (dyadicResidual f))) / Real.sqrt 8 := by
  let s := window (2 * X)
  let a := mean s f
  let b := mean s (dyadicResidual f)
  have hmin := variance_le_energy (window X) f ((a - b) / 2)
  have he := dyadic_difference_energy X f a b
  have htri := difference_energy_le s f (dyadicResidual f) a b
  change (∑ n ∈ window (2 * X), ((f n - a) - (dyadicResidual f n - b))^2) ≤
      (Real.sqrt (variance (window (2 * X)) f) +
        Real.sqrt (variance (window (2 * X)) (dyadicResidual f)))^2 at htri
  rw [he] at htri
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2 (by linarith only [hmin, htri])

/-- Same inverse estimate without subtracting a mean. -/
theorem dyadic_energy_root_le (X : ℕ) (f : ℕ → ℝ) :
    Real.sqrt (energy (window X) f 0) ≤
      (Real.sqrt (energy (window (2 * X)) f 0) +
        Real.sqrt (energy (window (2 * X)) (dyadicResidual f) 0)) / Real.sqrt 8 := by
  have he := dyadic_difference_energy X f 0 0
  have htri := difference_energy_le (window (2 * X)) f (dyadicResidual f) 0 0
  rw [he, sub_self, zero_div] at htri
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2 (by linarith only [htri])

#print axioms energy_decompose
#print axioms variance_affine
#print axioms fullDetector_variance_eq
#print axioms dyadicResidual_chebError
#print axioms mean_gap_sq_le
#print axioms window_pair_pullback
#print axioms dyadic_difference_energy
#print axioms difference_energy_le
#print axioms dyadic_variance_root_le
#print axioms dyadic_energy_root_le

end VortexIdeas.MbrCentered
