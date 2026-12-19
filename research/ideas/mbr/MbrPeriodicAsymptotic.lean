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

import MbrPeriodicSharp

/-!
# MBR 8.12: the actual asymptotic Type I estimate

The finite estimate with constant 576 is used unchanged. All parameters and
weights may vary with the integer height. The hypotheses need hold only
eventually. No estimate for the arithmetic Type II part is asserted.
-/

namespace VortexIdeas.MbrPeriodic
open Finset Filter
open scoped Topology Asymptotics

theorem recentredTypeIEnergy_nonneg (U X lo hi : ℕ) (g : ℕ → ℝ) :
    0 ≤ recentredTypeIEnergy U X lo hi g := by
  unfold recentredTypeIEnergy
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Normalize the sharp finite estimate using the sector threshold.
There is no division by U, so this includes U=0. -/
theorem recentredTypeI_normalized_sharp (U X lo hi : ℕ) (w : ℕ → ℝ)
    (ε : ℝ) (hX : 2 ≤ X) (hlo : 0 < lo) (hloX : lo ≤ 2 * X)
    (hhi : hi ≤ 2 * X) (hw : ∀ d ∈ Ioc lo hi, |w d| ≤ 1)
    (hTV : sectorVariation w lo hi ≤ 2)
    (hscale : (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U : ℝ) ^ 2 ≤ (lo : ℝ)) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * w d) /
      (X : ℝ) ^ 2 ≤ 576 * (Real.log (X : ℝ) / (X : ℝ) ^ ε) ^ 2 := by
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo
  have hp : 0 < (X : ℝ) ^ ε := Real.rpow_pos_of_pos hx _
  have hs0 : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U : ℝ) ^ 2 := by positivity
  have hroot : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = (X : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]
  have hs : ((U : ℝ) ^ 4 * (X : ℝ)) * ((X : ℝ) ^ ε) ^ 2 ≤ (lo : ℝ) ^ 2 := by
    calc
      _ = ((X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U : ℝ) ^ 2) ^ (2 : ℕ) := by
        rw [Real.rpow_add hx, mul_pow, mul_pow, hroot]
        ring
      _ ≤ _ := pow_le_pow_left₀ hs0 hscale 2
  have hs' : (U : ℝ) ^ 4 * (X : ℝ) ≤ (lo : ℝ) ^ 2 / ((X : ℝ) ^ ε) ^ 2 :=
    (le_div_iff₀ (pow_pos hp 2)).2 hs
  have hfin := recentredTypeI_energy_bump_sharp U X lo hi w hX hlo hloX hhi hw hTV
  calc
    _ ≤ (576 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 /
      (lo : ℝ) ^ 2) / (X : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hfin (sq_nonneg _)
    _ = (576 * (Real.log (X : ℝ)) ^ 2 * ((U : ℝ) ^ 4 * (X : ℝ))) /
        (lo : ℝ) ^ 2 := by field_simp [ne_of_gt hx, ne_of_gt hl] <;> ring
    _ ≤ (576 * (Real.log (X : ℝ)) ^ 2 * ((lo : ℝ) ^ 2 / ((X : ℝ) ^ ε) ^ 2)) /
        (lo : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by positivity)) (sq_nonneg _)
    _ = _ := by rw [div_pow]; field_simp [ne_of_gt hl, ne_of_gt hp] <;> ring

/-- Uniform little-o along natural heights, with variable cutoffs and weights. -/
theorem recentredTypeI_energy_ratio_tendsto_zero
    (U lo hi : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ X in atTop, 2 ≤ X ∧ 0 < lo X ∧ lo X ≤ 2 * X ∧ hi X ≤ 2 * X ∧
      (∀ d ∈ Ioc (lo X) (hi X), |w X d| ≤ 1) ∧
      sectorVariation (w X) (lo X) (hi X) ≤ 2 ∧
      (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U X : ℝ) ^ 2 ≤ (lo X : ℝ)) :
    Tendsto (fun X : ℕ => recentredTypeIEnergy (U X) X (lo X) (hi X)
      (fun d => Real.log (d : ℝ) * w X d) / (X : ℝ) ^ 2) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have htn : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ ε) atTop (𝓝 0) :=
    ht.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => (576 : ℝ)) atTop (𝓝 576) := tendsto_const_nhds
  have hlim : Tendsto (fun X : ℕ => 576 * (Real.log (X : ℝ) / (X : ℝ) ^ ε) ^ 2)
      atTop (𝓝 0) := by simpa using hc.mul (htn.pow 2)
  refine squeeze_zero' (Filter.Eventually.of_forall ?_) ?_ hlim
  · intro X
    exact div_nonneg (recentredTypeIEnergy_nonneg _ _ _ _ _) (sq_nonneg _)
  · filter_upwards [h] with X hX
    rcases hX with ⟨h2, h0, h1, hhi, hw, hTV, hscale⟩
    exact recentredTypeI_normalized_sharp (U X) X (lo X) (hi X) (w X) ε
      h2 h0 h1 hhi hw hTV hscale

/-- The same conclusion in Mathlib's little-o notation. -/
theorem recentredTypeI_energy_isLittleO
    (U lo hi : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ X in atTop, 2 ≤ X ∧ 0 < lo X ∧ lo X ≤ 2 * X ∧ hi X ≤ 2 * X ∧
      (∀ d ∈ Ioc (lo X) (hi X), |w X d| ≤ 1) ∧
      sectorVariation (w X) (lo X) (hi X) ≤ 2 ∧
      (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U X : ℝ) ^ 2 ≤ (lo X : ℝ)) :
    (fun X : ℕ => recentredTypeIEnergy (U X) X (lo X) (hi X)
      (fun d => Real.log (d : ℝ) * w X d)) =o[atTop] (fun X : ℕ => (X : ℝ) ^ 2) := by
  have hz : ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ 2 = 0 →
      recentredTypeIEnergy (U X) X (lo X) (hi X) (fun d => Real.log (d : ℝ) * w X d) = 0 := by
    filter_upwards [h] with X hX
    intro he
    have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by have := hX.1; omega)
    exact False.elim ((pow_ne_zero 2 (ne_of_gt hx)) he)
  exact (Asymptotics.isLittleO_iff_tendsto' hz).2
    (recentredTypeI_energy_ratio_tendsto_zero U lo hi w ε hε h)

#print axioms recentredTypeIEnergy_nonneg
#print axioms recentredTypeI_normalized_sharp
#print axioms recentredTypeI_energy_ratio_tendsto_zero
#print axioms recentredTypeI_energy_isLittleO

end VortexIdeas.MbrPeriodic
