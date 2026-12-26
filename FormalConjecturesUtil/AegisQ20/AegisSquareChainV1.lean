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
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisSquareHeightV1
public import FormalConjecturesUtil.AegisQ20.AegisThinPriceV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/Determinant/Twist/LongForms.lean (single lifts, chain, completion).
Feed the seven-sixths height into the determinant of the same chain.
Both completion costs together fit into one error unit.
-/

namespace New.Data
open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap
variable {P : Parameters} {D : Data P}

variable (D) in
theorem square_twists :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.liftRate * D.squareUnit / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- Choose the family that provides the smaller denominators.
  obtain ⟨θ, hθ⟩ := exists_square_family D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.liftRate * D.squareBudget) = D.liftRate * D.squareUnit / D.m := by
    rw [squareBudget]
    field_simp
  rw [← h_budget, ← mul_sub]
  exact square_lift_height hθ ⟨j, mem_Icc.1 hj⟩

lemma square_chain {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.liftRate * D.squareUnit / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.liftRate * D.squareUnit - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = D.mainAmount`.
  have h_lifts : HeightLe (D.targetDim * (D.liftRate * D.squareUnit - D.mainAmount))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
    field_simp
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

theorem square_long_exact {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - D.liftRate * D.squareUnit - D.b) ≤
      c + 2 * δ + (D.targetDim - (n : ℝ)) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ, h_single⟩ := D.square_twists
  obtain ⟨e, γ, hγ_ne, -, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ integralForms ι.place :=
    (hz_aux i).smul_lift_mem_integralForms ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.b + D.liftRate * D.squareUnit - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) := by
    simp only [volume_targetLattice]
    exact square_chain hθ h_single
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) +
      D.targetDim * (D.b + D.liftRate * D.squareUnit - D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg injective_lift_targetLattice h_indep h_card hθ.coprime
      hc hδ hγ_ne hz_int hz_short h_scalar h_volume
  have h_dim : (D.targetDim : ℝ) = n + n' := by exact_mod_cast h_card
  rw [show (D.targetDim:ℝ) - n = n' by linarith only [h_dim]]
  linarith only [h_nonneg]

/-- Allow the larger missing rank O(1/(b x₁²)). Its full cost still fits
inside half a unit, including the chain scalar. -/
lemma adaptive_completion (D : Data P) {n : ℕ}
    (hn : (1 - 4 / (D.b * D.x₁ ^ 2)) * D.targetDim ≤ n) :
    (D.targetDim - (n : ℝ)) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤
      D.targetDim * (12 * D.b) := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hx : 0 < D.x₁ := HasLogBound.pos D
  have h₀ : 1 ≤ D.b := D.le_of_hasLogBound
  have h₁ : 1 ≤ D.x₁ := D.le_of_hasLogBound
  have h₂ : 4 / D.x₁ ^ 2 ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ h₁)
  have hfew : (D.targetDim : ℝ) - n ≤ 4 / (D.b * D.x₁ ^ 2) * D.targetDim := by
    linarith only [hn]
  calc
    _ ≤ 4 / (D.b * D.x₁ ^ 2) * D.targetDim * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) :=
      mul_le_mul_of_nonneg_right hfew (by positivity)
    _ = D.targetDim * (8 * D.b + 4 / D.x₁ ^ 2) := by field
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [h₀,h₂]) (Nat.cast_nonneg _)

theorem adaptive_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / (D.b * D.x₁ ^ 2)) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - (D.liftRate + 1/2) * D.squareUnit) ≤ c + 2 * δ := by
  have hsmall : 26 * D.b ≤ D.squareUnit := by
    unfold squareUnit
    exact D.le_of_hasLogBound
  linarith only [square_long_exact hy hδ hc, D.adaptive_completion hn,
    mul_le_mul_of_nonneg_left hsmall D.targetDim.cast_nonneg]

/-- Preserve the original two-log API for the weighted argument. -/
theorem square_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / D.b ^ 2) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - 22 * D.squareUnit) ≤ c + 2 * δ := by
  have hscale : D.b * D.x₁ ^ 2 ≤ D.b ^ 2 := D.le_of_hasLogBound
  have hb : 0 < D.b := HasLogBound.pos D
  have hx : 0 < D.x₁ := HasLogBound.pos D
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (by positivity) hscale
  have hn' := (mul_le_mul_of_nonneg_right (sub_le_sub_left h₁ 1)
    (Nat.cast_nonneg (α := ℝ) D.targetDim)).trans hn
  have hrate : D.liftRate + 1/2 ≤ 22 := by linarith only [D.liftRate_le]
  have hunit : 0 ≤ D.squareUnit := by unfold squareUnit; exact (HasLogBound.pos D).le
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hrate hunit) D.mainAmount) (Nat.cast_nonneg _)).trans
      (adaptive_long hy hn' hδ hc)

#print axioms square_long_exact
#print axioms adaptive_completion
#print axioms adaptive_long
#print axioms square_chain
#print axioms square_long
end New.Data
