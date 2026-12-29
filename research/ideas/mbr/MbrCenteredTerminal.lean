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

import MbrCenteredTransfer

/-!
# Centered MBR: discharge the backward terminal from sublinear growth

The terminal follows from sublinearity, not from any RH-strength power bound.
The arithmetic centered residual bound is still a separate obligation.
-/

namespace VortexIdeas.MbrCentered
open Finset Filter
open scoped Topology

theorem rootVar_uniform (Y : ℕ) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ n ∈ window Y, |f n| ≤ B) :
    rootVar Y f ≤ Real.sqrt (Y : ℝ) * B := by
  have hcard : (window Y).card = Y := by
    unfold window
    rw [Nat.card_Ico]
    omega
  have he : energy (window Y) f 0 ≤ (Y : ℝ) * B^2 := by
    unfold energy
    calc
      _ ≤ ∑ n ∈ window Y, B^2 := by
        refine sum_le_sum fun n hn => ?_
        rw [sub_zero, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf n hn) 2
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]
  unfold rootVar
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (Y : ℝ))]
  exact (variance_le_energy _ _ 0).trans he

private theorem sqrt_eight_eq : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
  calc
    _ = Real.sqrt (4 * 2) := by norm_num
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), show Real.sqrt 4 = 2 by norm_num]

theorem sqrt_height_scale (X j : ℕ) :
    Real.sqrt ((2^j * X : ℕ) : ℝ) * ((2^j * X : ℕ) : ℝ) =
      (Real.sqrt 8)^j * (Real.sqrt (X : ℝ) * (X : ℝ)) := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (2 : ℝ)^(j+1) * (X : ℝ) = 2 * ((2 : ℝ)^j * (X : ℝ)) := by
      rw [pow_succ]
      ring
    rw [h, Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ))]
    calc
      _ = (2 * Real.sqrt 2) *
          (Real.sqrt ((2 : ℝ)^j * (X : ℝ)) * ((2 : ℝ)^j * (X : ℝ))) := by ring
      _ = _ := by rw [ih, pow_succ, sqrt_eight_eq]; ring

private theorem index_le_two_pow (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^j := by positivity
    omega

/-- A purely sublinear pointwise hypothesis discharges the terminal limit. -/
theorem reverseScale_tendsto_zero_of_sublinear (X : ℕ) (hX : 0 < X) (f : ℕ → ℝ)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ η * (n : ℝ)) :
    Tendsto (fun j : ℕ => reverseScale X j f) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let K : ℝ := Real.sqrt (X : ℝ) * (X : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let η : ℝ := ε / (2 * (2*K+1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,hN⟩ := hsub η hη
  refine ⟨N, ?_⟩
  intro j hj
  let Y : ℕ := 2^j * X
  have hNY : N ≤ Y := by
    calc
      N ≤ j := hj
      _ ≤ 2^j := index_le_two_pow j
      _ ≤ Y := by
        dsimp [Y]
        simpa using Nat.mul_le_mul_left (2^j) (show 1 ≤ X by omega)
  have hpoint : ∀ n ∈ window Y, |f n| ≤ 2*η*(Y : ℝ) := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp (show n ∈ Ico Y (2*Y) from hn)
    have hnR : (n : ℝ) ≤ 2*(Y : ℝ) := by exact_mod_cast hn2.le
    calc
      _ ≤ η*(n : ℝ) := hN n (hNY.trans hn1)
      _ ≤ η*(2*(Y : ℝ)) := mul_le_mul_of_nonneg_left hnR hη.le
      _ = _ := by ring
  have hden : 0 < (Real.sqrt (8 : ℝ))^j := by positivity
  have hbound : reverseScale X j f ≤ 2*η*K := by
    unfold reverseScale
    apply (div_le_iff₀ hden).2
    calc
      rootVar Y f ≤ Real.sqrt (Y : ℝ) * (2*η*(Y : ℝ)) :=
        rootVar_uniform Y f _ (by positivity) hpoint
      _ = 2*η*(Real.sqrt (Y : ℝ)*(Y : ℝ)) := by ring
      _ = _ := by dsimp [Y,K]; rw [sqrt_height_scale X j]; ring
  have hnon : 0 ≤ reverseScale X j f := by unfold reverseScale rootVar; positivity
  have hlt : 2*η*K < ε := by
    dsimp [η]
    have hd : 0 < 2*(2*K+1) := by positivity
    calc
      _ = (2*ε*K)/(2*(2*K+1)) := by ring
      _ < ε := by
        apply (div_lt_iff₀ hd).2
        nlinarith only [hε, mul_nonneg hε.le hK]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  exact hbound.trans_lt hlt

/-- The backward variance transfer no longer needs a separately assumed limit
when f is sublinear.  The residual bound remains explicit. -/
theorem dyadic_variance_inverse_of_sublinear (X : ℕ) (hX : 0 < X) (f : ℕ → ℝ)
    (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (hsub : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N, |f n| ≤ η*(n : ℝ))
    (hB : ∀ j : ℕ, reverseScale X (j+1) (dyadicResidual f) ≤ C*r^j) :
    rootVar X f ≤ C/(1-r) :=
  dyadic_variance_inverse X f C r hC hr hr1 hB
    (reverseScale_tendsto_zero_of_sublinear X hX f hsub)

#print axioms rootVar_uniform
#print axioms sqrt_height_scale
#print axioms reverseScale_tendsto_zero_of_sublinear
#print axioms dyadic_variance_inverse_of_sublinear

end VortexIdeas.MbrCentered
