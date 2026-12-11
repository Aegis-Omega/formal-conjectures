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

import MbrCenteredTerminal

/-!
# Quantitative inverse of the centered dyadic detector

For a power bound with exponent α < 3/2 on the L² norm of the residual,
the reverse iteration has an explicit geometric constant and preserves α.
A parity term of size at most √X is harmless for α ≥ 1/2.
No arithmetic residual estimate is assumed proved.
-/

namespace VortexIdeas.MbrCentered
open Finset Filter
open scoped Topology
open VortexIdeas.MbrChebyshev (ψ)

theorem dyadic_height_rpow (X j : ℕ) (a : ℝ) :
    ((↑(2^j * X : ℕ) : ℝ) ^ a) = ((2 : ℝ)^a)^j * (X : ℝ)^a := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)) j a,
    mul_comm (j : ℝ) a, Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_natCast]

theorem sqrt_eight_rpow : Real.sqrt (8 : ℝ) = (2 : ℝ)^((3 : ℝ)/2) := by
  rw [show (8 : ℝ) = (2 : ℝ)^(3 : ℕ) by norm_num, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)) 3]
  norm_num

noncomputable def powerRatio (a : ℝ) : ℝ := (2 : ℝ)^a / Real.sqrt 8

theorem powerRatio_pos (a : ℝ) : 0 < powerRatio a := by
  unfold powerRatio
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by positivity)

theorem powerRatio_lt_one (a : ℝ) (ha : a < (3 : ℝ)/2) : powerRatio a < 1 := by
  unfold powerRatio
  rw [sqrt_eight_rpow]
  apply (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).2
  simpa using Real.rpow_lt_rpow_of_exponent_lt (show 1 < (2 : ℝ) by norm_num) ha

/-- Explicit geometric inverse with the same power exponent. -/
theorem rootVar_of_residual_power (X : ℕ) (hX : 0 < X) (f : ℕ → ℝ)
    (a C : ℝ) (ha : a < (3 : ℝ)/2) (hC : 0 ≤ C)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ η * (n : ℝ))
    (hR : ∀ Y : ℕ, X ≤ Y → rootVar Y (dyadicResidual f) ≤ C * (Y : ℝ)^a) :
    rootVar X f ≤ (C * powerRatio a / (1 - powerRatio a)) * (X : ℝ)^a := by
  let q := powerRatio a
  have hq : 0 < q := powerRatio_pos a
  have hq1 : q < 1 := powerRatio_lt_one a ha
  have hB : ∀ j : ℕ, reverseScale X (j+1) (dyadicResidual f) ≤
      (C * (X : ℝ)^a * q) * q^j := by
    intro j
    have hYX : X ≤ 2^(j+1) * X := by
      have hpos : 0 < (2 : ℕ)^(j+1) := by positivity
      simpa using Nat.mul_le_mul_right X (show 1 ≤ (2 : ℕ)^(j+1) by omega)
    unfold reverseScale
    calc
      _ ≤ (C * ((↑(2^(j+1)*X : ℕ) : ℝ)^a)) / (Real.sqrt 8)^(j+1) :=
        div_le_div_of_nonneg_right (hR _ hYX) (by positivity)
      _ = C * (X : ℝ)^a * (((2 : ℝ)^a)^(j+1) / (Real.sqrt 8)^(j+1)) := by
        rw [dyadic_height_rpow]; ring
      _ = _ := by rw [← div_pow, ← show q = (2 : ℝ)^a / Real.sqrt 8 from rfl, pow_succ]; ring
  have h := dyadic_variance_inverse_of_sublinear X hX f (C * (X : ℝ)^a * q) q
    (by positivity) hq.le hq1 hsub hB
  calc
    _ ≤ (C * (X : ℝ)^a * q) / (1-q) := h
    _ = _ := by change _ = (C*q/(1-q))*(X : ℝ)^a; ring

/-- The parity correction between ψ and ψ−id has energy at most X. -/
theorem parity_energy_le (X : ℕ) :
    energy (window X) (fun n => ((n % 2 : ℕ) : ℝ)) 0 ≤ (X : ℝ) := by
  have hcard : (window X).card = X := by unfold window; rw [Nat.card_Ico]; omega
  unfold energy
  calc
    _ ≤ ∑ n ∈ window X, (1 : ℝ) := by
      refine sum_le_sum fun n _ => ?_
      rw [sub_zero]
      have h : n % 2 ≤ 1 := by omega
      have hR : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h
      nlinarith only [hR, mul_nonneg (show 0 ≤ ((n % 2 : ℕ) : ℝ) by positivity)
        (sub_nonneg.mpr hR)]
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; ring

theorem rootVar_chebError_residual_le (X : ℕ) :
    rootVar X (dyadicResidual chebError) ≤
      rootVar X (dyadicResidual ψ) + Real.sqrt (X : ℝ) := by
  have heq : variance (window X) (dyadicResidual chebError) =
      variance (window X) (fun n => dyadicResidual ψ n - ((n % 2 : ℕ) : ℝ)) := by
    apply variance_congr_on
    intro n _
    linarith only [dyadicResidual_chebError n]
  unfold rootVar
  rw [heq]
  exact (variance_sub_le (window X) (dyadicResidual ψ) (fun n => ((n % 2 : ℕ) : ℝ))).trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (parity_energy_le X)))

/-- Only the centered arithmetic residual remains as a power-bound premise. -/
theorem rootVar_chebError_of_residual_power (X : ℕ) (hX : 0 < X)
    (a C : ℝ) (ha0 : (1 : ℝ)/2 ≤ a) (ha : a < (3 : ℝ)/2) (hC : 0 ≤ C)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |chebError n| ≤ η * (n : ℝ))
    (hR : ∀ Y : ℕ, X ≤ Y → rootVar Y (dyadicResidual ψ) ≤ C * (Y : ℝ)^a) :
    rootVar X chebError ≤ ((C+1) * powerRatio a / (1-powerRatio a)) * (X : ℝ)^a := by
  apply rootVar_of_residual_power X hX chebError a (C+1) ha (by positivity) hsub
  intro Y hY
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hs : Real.sqrt (Y : ℝ) ≤ (Y : ℝ)^a := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hYr ha0
  calc
    _ ≤ rootVar Y (dyadicResidual ψ) + Real.sqrt (Y : ℝ) := rootVar_chebError_residual_le Y
    _ ≤ C*(Y : ℝ)^a + (Y : ℝ)^a := add_le_add (hR Y hY) hs
    _ = _ := by ring

#print axioms dyadic_height_rpow
#print axioms sqrt_eight_rpow
#print axioms powerRatio_lt_one
#print axioms rootVar_of_residual_power
#print axioms parity_energy_le
#print axioms rootVar_chebError_residual_le
#print axioms rootVar_chebError_of_residual_power

end VortexIdeas.MbrCentered
