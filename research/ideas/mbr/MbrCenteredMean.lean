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

import MbrCenteredPower

/-!
# Recover the dyadic mean mode from overlapping variances

If the centered root energy has exponent a > 1/2, the local means
can be chained from one fixed base window. The full, uncentered
dyadic energy has the same exponent as the centered one.
-/

namespace VortexIdeas.MbrCentered
open Finset
open VortexIdeas.MbrChebyshev (ψ)

theorem rootVar_sq (Y : ℕ) (f : ℕ → ℝ) :
    (rootVar Y f)^2 = variance (window Y) f := by
  exact Real.sq_sqrt (variance_nonneg _ _)

theorem dyadic_mean_gap_power (Y : ℕ) (hY : 0 < Y) (f : ℕ → ℝ)
    (a D : ℝ) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hV : ∀ Z : ℕ, 0 < Z → rootVar Z f ≤ D * (Z : ℝ)^a) :
    |mean (window (2*Y)) f - mean (window (4*Y)) f| ≤
      (4*D*(4 : ℝ)^a) * (Y : ℝ)^(a-1/2) := by
  let M : ℝ := D * ((4*Y : ℕ) : ℝ)^a
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmax : ∀ Z : ℕ, 0 < Z → Z ≤ 4*Y → variance (window Z) f ≤ M^2 := by
    intro Z hZ hZY
    have hZR : (Z : ℝ) ≤ ((4*Y : ℕ) : ℝ) := by exact_mod_cast hZY
    have hh : rootVar Z f ≤ M := (hV Z hZ).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hZR ha) hD)
    rw [← rootVar_sq]
    exact pow_le_pow_left₀ (by unfold rootVar; positivity) hh 2
  have h2 := hmax (2*Y) (by omega) (by omega)
  have h3 := hmax (3*Y) (by omega) (by omega)
  have h4 := hmax (4*Y) (by omega) (by omega)
  let z := mean (window (2*Y)) f - mean (window (4*Y)) f
  have hsq : (Y : ℝ)*z^2 ≤ (4*M)^2 := by
    have h := dyadic_mean_gap_sq_le Y f
    change (Y : ℝ)*z^2 ≤ _ at h
    nlinarith only [h,h2,h3,h4]
  have hpos : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hh : Real.sqrt (Y : ℝ) * |z| ≤ 4*M := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hpos.le, sq_abs]
    exact hsq
  have he : |z| ≤ 4*M / Real.sqrt (Y : ℝ) :=
    (le_div_iff₀ (Real.sqrt_pos.2 hpos)).2 (by simpa [mul_comm] using hh)
  calc
    _ ≤ 4*M / Real.sqrt (Y : ℝ) := he
    _ = _ := by
      dsimp [M]
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) hpos.le,
        Real.sqrt_eq_rpow, Real.rpow_sub hpos]
      ring

noncomputable def meanGrowth (a : ℝ) : ℝ := (2 : ℝ)^(a-1/2)

noncomputable def meanStepConstant (a D : ℝ) : ℝ := 4*D*(4 : ℝ)^a

noncomputable def meanBaseConstant (f : ℕ → ℝ) (a D : ℝ) : ℝ :=
  |mean (window 2) f| + meanStepConstant a D / (meanGrowth a - 1)

theorem meanGrowth_gt_one (a : ℝ) (ha : (1 : ℝ)/2 < a) : 1 < meanGrowth a := by
  unfold meanGrowth
  exact Real.one_lt_rpow (by norm_num) (sub_pos.mpr ha)

theorem meanStepConstant_nonneg (a D : ℝ) (hD : 0 ≤ D) :
    0 ≤ meanStepConstant a D := by unfold meanStepConstant; positivity

theorem meanBaseConstant_nonneg (f : ℕ → ℝ) (a D : ℝ)
    (ha : (1 : ℝ)/2 < a) (hD : 0 ≤ D) :
    0 ≤ meanBaseConstant f a D := by
  unfold meanBaseConstant
  exact add_nonneg (abs_nonneg _) (div_nonneg (meanStepConstant_nonneg a D hD)
    (sub_nonneg.mpr (meanGrowth_gt_one a ha).le))

private theorem two_pow_rpow (j : ℕ) (b : ℝ) :
    ((↑((2 : ℕ)^j) : ℝ)^b) = ((2 : ℝ)^b)^j := by
  simpa using dyadic_height_rpow 1 j b

/-- Uniform dyadic mean bound, with just one fixed base constant. -/
theorem dyadic_mean_power (f : ℕ → ℝ) (a D : ℝ)
    (ha : (1 : ℝ)/2 < a) (hD : 0 ≤ D)
    (hV : ∀ Z : ℕ, 0 < Z → rootVar Z f ≤ D * (Z : ℝ)^a) (j : ℕ) :
    |mean (window (2^(j+1))) f| ≤ meanBaseConstant f a D *
      ((↑((2 : ℕ)^(j+1)) : ℝ)^(a-1/2)) := by
  let q := meanGrowth a
  let K := meanStepConstant a D
  let L := meanBaseConstant f a D
  have hq : 1 < q := meanGrowth_gt_one a ha
  have hq0 : 0 < q := by linarith
  have hK : 0 ≤ K := meanStepConstant_nonneg a D hD
  have hL : 0 ≤ L := meanBaseConstant_nonneg f a D ha hD
  have hLK : K ≤ L*(q-1) := by
    have hd : 0 < q-1 := by linarith
    have he : (K/(q-1))*(q-1) = K := div_mul_cancel₀ _ (ne_of_gt hd)
    change K ≤ (|mean (window 2) f| + K/(q-1))*(q-1)
    rw [add_mul, he]
    exact le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hd.le)
  have hmain : ∀ k : ℕ, |mean (window (2^(k+1))) f| ≤ L*q^k := by
    intro k
    induction k with
    | zero =>
      norm_num
      change |mean (window 2) f| ≤ L
      exact le_add_of_nonneg_right (div_nonneg hK (by linarith))
    | succ k ih =>
      have hY : 0 < (2 : ℕ)^k := by positivity
      have hg := dyadic_mean_gap_power (2^k) hY f a D (by linarith) hD hV
      rw [two_pow_rpow] at hg
      change |mean (window (2*2^k)) f - mean (window (4*2^k)) f| ≤ K*q^k at hg
      have he1 : 2*2^k = (2 : ℕ)^(k+1) := by rw [pow_succ]; ring
      have he2 : 4*2^k = (2 : ℕ)^((k+1)+1) := by rw [pow_succ,pow_succ]; ring
      rw [he1,he2] at hg
      let A := mean (window (2^(k+1))) f
      let B := mean (window (2^((k+1)+1))) f
      change |A| ≤ L*q^k at ih
      change |A-B| ≤ K*q^k at hg
      have hab : |B| ≤ |A| + |A-B| := by
        calc
          |B| = |A-(A-B)| := by ring_nf
          _ ≤ |A| + |A-B| := abs_sub _ _
      change |B| ≤ L*q^(k+1)
      calc
        _ ≤ L*q^k + K*q^k := hab.trans (add_le_add ih hg)
        _ ≤ L*q^k + (L*(q-1))*q^k :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hLK (pow_nonneg hq0.le _))
        _ = _ := by rw [pow_succ]; ring
  rw [two_pow_rpow]
  change _ ≤ L*q^(j+1)
  apply (hmain j).trans
  rw [pow_succ]
  nlinarith only [mul_nonneg (mul_nonneg hL (pow_nonneg hq0.le j)) (sub_nonneg.mpr hq.le)]

/-- Restore the uncentered L² energy on every dyadic window Y=2^(j+1).
No global mean assumption is required. -/
theorem dyadic_energy_power (f : ℕ → ℝ) (a D : ℝ)
    (ha : (1 : ℝ)/2 < a) (hD : 0 ≤ D)
    (hV : ∀ Z : ℕ, 0 < Z → rootVar Z f ≤ D * (Z : ℝ)^a) (j : ℕ) :
    energy (window (2^(j+1))) f 0 ≤
      (D^2 + (meanBaseConstant f a D)^2) *
        (((↑((2 : ℕ)^(j+1)) : ℝ)^a)^2) := by
  let Y : ℕ := 2^(j+1)
  let L := meanBaseConstant f a D
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hp : 0 < (Y : ℝ) := by exact_mod_cast hY
  have hL : 0 ≤ L := meanBaseConstant_nonneg f a D ha hD
  have hv : variance (window Y) f ≤ (D*(Y : ℝ)^a)^2 := by
    rw [← rootVar_sq]
    exact pow_le_pow_left₀ (by unfold rootVar; positivity) (hV Y hY) 2
  have hm := dyadic_mean_power f a D ha hD hV j
  change |mean (window Y) f| ≤ L*(Y : ℝ)^(a-1/2) at hm
  have hmsq : (mean (window Y) f)^2 ≤ (L*(Y : ℝ)^(a-1/2))^2 := by
    rw [← sq_abs (mean (window Y) f)]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hcard : (window Y).card = Y := by unfold window; rw [Nat.card_Ico]; omega
  change energy (window Y) f 0 ≤ (D^2+L^2)*((Y : ℝ)^a)^2
  rw [energy_decompose, hcard, sub_zero]
  calc
    _ ≤ (D*(Y : ℝ)^a)^2 + (Y : ℝ)*(L*(Y : ℝ)^(a-1/2))^2 :=
      add_le_add hv (mul_le_mul_of_nonneg_left hmsq hp.le)
    _ = _ := by
      rw [Real.rpow_sub hp, ← Real.sqrt_eq_rpow]
      simp only [mul_pow, div_pow, Real.sq_sqrt hp.le]
      field_simp [ne_of_gt hp] <;> ring

/-- The centered arithmetic residual controls full Chebyshev dyadic energy,
conditionally on sublinearity and the centered residual estimate. -/
theorem chebError_dyadic_energy_of_centered_residual (a C : ℝ)
    (ha0 : (1 : ℝ)/2 < a) (ha : a < (3 : ℝ)/2) (hC : 0 ≤ C)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |chebError n| ≤ η*(n : ℝ))
    (hR : ∀ Y : ℕ, 0 < Y → rootVar Y (dyadicResidual ψ) ≤ C*(Y : ℝ)^a) (j : ℕ) :
    let D := (C+1)*powerRatio a/(1-powerRatio a)
    energy (window (2^(j+1))) chebError 0 ≤
      (D^2+(meanBaseConstant chebError a D)^2) *
        (((↑((2 : ℕ)^(j+1)) : ℝ)^a)^2) := by
  let D := (C+1)*powerRatio a/(1-powerRatio a)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact div_nonneg (mul_nonneg (by linarith) (powerRatio_pos a).le)
      (sub_nonneg.mpr (powerRatio_lt_one a ha).le)
  apply dyadic_energy_power chebError a D ha0 hD
  intro Y hY
  apply rootVar_chebError_of_residual_power Y hY a C ha0.le ha hC hsub
  intro Z hYZ
  exact hR Z (by omega)

#print axioms rootVar_sq
#print axioms dyadic_mean_gap_power
#print axioms dyadic_mean_power
#print axioms dyadic_energy_power
#print axioms chebError_dyadic_energy_of_centered_residual

end VortexIdeas.MbrCentered
