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

import MbrCenteredResidual

/-!
# Centered MBR: reverse dyadic transfer and overlapping means

These are deterministic estimates, not a bound on the arithmetic residual.
The terminal limit in the backward iteration is explicit.
-/

namespace VortexIdeas.MbrCentered
open Finset Filter
open scoped Topology

theorem reverse_geometric_bound (A B : ℕ → ℝ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ j : ℕ, A j ≤ A (j+1) + B (j+1))
    (hB : ∀ j : ℕ, B (j+1) ≤ C * r^j)
    (hlim : Tendsto A atTop (𝓝 0)) :
    A 0 ≤ C / (1-r) := by
  have hfin : ∀ k : ℕ, A 0 ≤ A k + C * ∑ j ∈ range k, r^j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hs := hstep k
      have hb := hB k
      linarith only [ih, hs, hb]
  have hbound : ∀ k : ℕ, A 0 ≤ A k + C/(1-r) := by
    intro k
    have hsum : (∑ j ∈ range k, r^j) ≤ 1/(1-r) := by
      apply (le_div_iff₀ (sub_pos.mpr hr1)).2
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hr k)
    have h := mul_le_mul_of_nonneg_left hsum hC
    calc
      _ ≤ A k + C * (∑ j ∈ range k, r^j) := hfin k
      _ ≤ A k + C * (1/(1-r)) := add_le_add le_rfl h
      _ = _ := by ring
  have ht : Tendsto (fun k => A k + C/(1-r)) atTop (𝓝 (C/(1-r))) := by
    simpa only [zero_add] using hlim.add tendsto_const_nhds
  exact ge_of_tendsto' ht hbound

noncomputable def rootVar (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  Real.sqrt (variance (window X) f)

noncomputable def reverseScale (X j : ℕ) (f : ℕ → ℝ) : ℝ :=
  rootVar (2^j * X) f / (Real.sqrt 8)^j

theorem reverseScale_step (X j : ℕ) (f : ℕ → ℝ) :
    reverseScale X j f ≤ reverseScale X (j+1) f +
      reverseScale X (j+1) (dyadicResidual f) := by
  have h := dyadic_variance_root_le (2^j * X) f
  have he : 2 * (2^j * X) = 2^(j+1) * X := by rw [pow_succ]; ring
  rw [he] at h
  have hp : 0 ≤ (Real.sqrt (8 : ℝ))^j := by positivity
  calc
    reverseScale X j f ≤
        ((rootVar (2^(j+1) * X) f + rootVar (2^(j+1) * X) (dyadicResidual f)) /
          Real.sqrt 8) / (Real.sqrt 8)^j := div_le_div_of_nonneg_right h hp
    _ = _ := by
      unfold reverseScale
      rw [← add_div, div_div, pow_succ]
      ring

/-- Reverse iteration: summable residual plus vanishing terminal value. -/
theorem dyadic_variance_inverse (X : ℕ) (f : ℕ → ℝ) (C r : ℝ)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hB : ∀ j : ℕ, reverseScale X (j+1) (dyadicResidual f) ≤ C * r^j)
    (hlim : Tendsto (fun j => reverseScale X j f) atTop (𝓝 0)) :
    rootVar X f ≤ C/(1-r) := by
  have h := reverse_geometric_bound (fun j => reverseScale X j f)
    (fun j => reverseScale X j (dyadicResidual f)) C r hC hr hr1
    (fun j => reverseScale_step X j f) hB hlim
  simpa [reverseScale] using h

theorem overlap_left (Y : ℕ) :
    window (2*Y) ∩ window (3*Y) = Ico (3*Y) (4*Y) := by
  ext n
  simp only [window, mem_inter, mem_Ico]
  omega

theorem overlap_right (Y : ℕ) :
    window (3*Y) ∩ window (4*Y) = Ico (4*Y) (6*Y) := by
  ext n
  simp only [window, mem_inter, mem_Ico]
  omega

/-- Independent optimal means on adjacent dyadic windows cannot drift without
paying variance on the two windows and their overlapping bridge. -/
theorem dyadic_mean_gap_sq_le (Y : ℕ) (f : ℕ → ℝ) :
    (Y : ℝ) * (mean (window (2*Y)) f - mean (window (4*Y)) f)^2 ≤
      4 * variance (window (2*Y)) f + 8 * variance (window (3*Y)) f +
        4 * variance (window (4*Y)) f := by
  have h1 := mean_gap_sq_le (window (2*Y)) (window (3*Y)) f
  have h2 := mean_gap_sq_le (window (3*Y)) (window (4*Y)) f
  rw [overlap_left, Nat.card_Ico, show 4*Y - 3*Y = Y by omega] at h1
  rw [overlap_right, Nat.card_Ico, show 6*Y - 4*Y = 2*Y by omega, Nat.cast_mul, Nat.cast_ofNat] at h2
  let a := mean (window (2*Y)) f
  let b := mean (window (3*Y)) f
  let c := mean (window (4*Y)) f
  change (Y : ℝ) * (a-b)^2 ≤ _ at h1
  change 2 * (Y : ℝ) * (b-c)^2 ≤ _ at h2
  have hY : 0 ≤ (Y : ℝ) := by positivity
  have h2' : (Y : ℝ) * (b-c)^2 ≤
      2 * variance (window (3*Y)) f + 2 * variance (window (4*Y)) f := by
    refine le_trans ?_ h2
    nlinarith only [mul_nonneg hY (sq_nonneg (b-c))]
  have ht : (a-c)^2 ≤ 2*(a-b)^2 + 2*(b-c)^2 := by
    nlinarith only [sq_nonneg ((a-b)-(b-c))]
  change (Y : ℝ) * (a-c)^2 ≤ _
  calc
    _ ≤ (Y : ℝ) * (2*(a-b)^2 + 2*(b-c)^2) := mul_le_mul_of_nonneg_left ht hY
    _ ≤ _ := by nlinarith only [h1,h2']

/-- A bounded additive perturbation is harmless for centered energy. -/
theorem variance_sub_le (s : Finset ℕ) (f g : ℕ → ℝ) :
    Real.sqrt (variance s (fun n => f n - g n)) ≤
      Real.sqrt (variance s f) + Real.sqrt (energy s g 0) := by
  have hmin := variance_le_energy s (fun n => f n - g n) (mean s f)
  have htri := difference_energy_le s f g (mean s f) 0
  have he : energy s (fun n => f n - g n) (mean s f) =
      ∑ n ∈ s, ((f n - mean s f) - (g n - 0))^2 := by
    unfold energy
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at hmin
  change _ ≤ (Real.sqrt (variance s f) + Real.sqrt (energy s g 0))^2 at htri
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hmin.trans htri⟩

#print axioms reverse_geometric_bound
#print axioms reverseScale_step
#print axioms dyadic_variance_inverse
#print axioms dyadic_mean_gap_sq_le
#print axioms variance_sub_le

end VortexIdeas.MbrCentered
