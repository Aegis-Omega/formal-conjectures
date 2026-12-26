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

public import FormalConjecturesUtil.AegisQ20.AegisSquareValueV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareFamilyV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/OneLift/LiftVolumeHeight.lean (heightLe_liftDeterminant_ratio).
Retain the actual m²/x through the determinant and its normalization.
-/

namespace New.Data
open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder
variable {P : Parameters} {D : Data P}

/-- The same m enters both the archimedean height and the signed sum.
Keep its square until the final division by m. -/
noncomputable def liftRate (D : Data P) : ℝ := 9 + 3 * ((D.m : ℝ)^2 / D.x)

lemma liftRate_le (D : Data P) : D.liftRate ≤ 21 := by
  have hx : 0 < D.x := HasLogBound.pos D
  have hm := (div_le_iff₀ hx).mpr D.m_sq_mem_Icc.2
  unfold liftRate
  linarith only [hm]

/-- On the whole dyadic rounding interval the worst normalized endpoint is
m = √x. Taking m = 2√x in the numerator and m = √x in the denominator
independently would charge 21 instead of 12. -/
lemma liftRate_scaled (D : Data P) : D.liftRate * √D.x ≤ 12 * D.m := by
  have hx : 0 < D.x := HasLogBound.pos D
  have hs := Real.sqrt_pos.mpr hx
  have hl : √D.x ≤ D.m := Real.sqrt_le_iff.mpr ⟨by positivity,D.m_sq_mem_Icc.1⟩
  have hu : (D.m : ℝ) ≤ 2 * √D.x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx.le]
    norm_num
    exact D.m_sq_mem_Icc.2
  have hcancel : ((D.m:ℝ)^2 / D.x) * √D.x * √D.x = (D.m:ℝ)^2 := by
    rw [mul_assoc, Real.mul_self_sqrt hx.le, div_mul_cancel₀ _ hx.ne']
  apply le_of_mul_le_mul_right _ hs
  unfold liftRate
  linarith only [hcancel, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr
    (show (D.m:ℝ) ≤ 3 * √D.x by linarith only [hu,hs]))]

lemma square_denominator (D : Data P) :
    3 * (D.f * D.m * D.b * (D.logB * (D.logX₁ + Real.exp 1000))) + 10 * D.m * D.x₁ ≤
      (D.liftRate - 8) * (D.k * D.squareBudget) := by
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk : (0 : ℝ) < D.k := HasLogBound.pos D
  apply le_of_mul_le_mul_right _ hm
  have he : (D.k : ℝ) * D.squareBudget * D.m = D.squareUnit := by
    rw [squareBudget]
    field_simp
  have he₁ : 10 * D.m * D.x₁ * D.m ≤ D.squareUnit := by
    unfold squareUnit
    exact D.le_of_hasLogBound
  have hL : 0 < D.logB := HasLogBound.pos D
  have hb : 0 < D.b := HasLogBound.pos D
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hx : 0 < D.x := HasLogBound.pos D
  have he₂ : 3 * (D.f * D.m * D.b * (D.logB * (D.logX₁ + Real.exp 1000))) * D.m =
      (D.liftRate - 9) * D.squareUnit := by
    unfold liftRate squareUnit
    rw [D.cast_a]
    field_simp
    ring
  rw [mul_assoc (D.liftRate - 8), he]
  linarith only [he₁, he₂]

lemma square_lift_height {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.SquareFamily θ)
    (j : D.LiftIndex) :
    HeightLe (D.targetDim * (D.k * (D.liftRate * D.squareBudget - D.directionAmount)))
      fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- The ratio is `det (pr U_ξ) / det (pr U_1)` times the `d`-th power of the inverse ratio of
  -- Hecke values.
  obtain ⟨β, hβ_sum, hβ_denom⟩ : ∃ β : ℕ → ℝ, D.SquareDenominator θ j β :=
    hθ.exists_denominator_bound j
  rw [D.targetDim_eq_finrank_goodForms_spaceW j]
  have hU : IsComparisonOperator j (comparisonOp j) := isComparisonOperator_comparisonOp j
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  obtain ⟨C, hC, h_cancel⟩ : ∃ C : ℂ, C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (comparisonOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d :=
    hU.exists_normDet_sq_mul_det_eq
  set A : ℝ := D.f * D.m * D.b * (D.logB * (D.logX₁ + Real.exp 1000))
  let Δ (ϑ : D.Twist) : ℂ := (liftCompression (comparisonOp j) ϑ).det
  have h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0 := hU.ratio_ne_zero
  have hΔ_ne (ϑ : D.Twist) : Δ ϑ ≠ 0 :=
    right_ne_zero_of_mul ((h_cancel ϑ).trans_ne (mul_ne_zero hC (pow_ne_zero d (h_ratio ϑ))))
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (Δ 1)‖ ≤ exp (d * (3 * A)) := hU.norm_map_det_liftCompression_le σ
  have h_padic (ι : PrimePadicIso) :
      ‖ι.iso (Δ ((θ ι).powTwist j))‖ ≤ exp (d * (D.r * β ι.prime)) :=
    hU.norm_padic_det_liftCompression_le ((θ ι).powTwist j) ι (hθ.coprime ι)
      (hβ_denom ι).clearsProjection
  -- Take `Δ 1` as the denominator; its conjugates and the norms of `Δ ξ` at `ι` bound the height.
  have h_height : HeightLe (d * (3 * A) + d * (D.r * D.squareBudget))
      fun ι : PrimePadicIso ↦ Δ ((θ ι).powTwist j) / Δ 1 := by
    refine .of_mul_le (e := fun l : ℕ ↦ d * (D.r * β l)) (hΔ_ne 1) h_arch (fun ι ↦ ?_)
      fun T hT ↦ ?_
    · simpa only [mul_div_cancel₀ _ (hΔ_ne 1)] using h_padic ι
    · grw [← mul_sum, ← mul_sum, hβ_sum T hT]
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div_square hθ j).pow d)).mono ?_ fun ι ↦ ?_
  · have h_bound : 3 * A + D.r * D.squareBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.squareBudget - D.directionAmount)) ≤
        D.k * (D.liftRate * D.squareBudget - D.directionAmount) := by
      have hr : (D.r : ℝ) ≤ 2 * D.k := by exact_mod_cast D.r_le_two_mul_k
      have hp : 0 ≤ D.squareBudget := by
        unfold squareBudget squareUnit
        exact (HasLogBound.pos D).le
      unfold A
      linarith only [D.square_denominator,mul_le_mul_of_nonneg_right hr hp]
    rw [← mul_add, ← mul_add]
    gcongr
  · set ρ : ℂ := heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1
    have h_twist : D.liftDeterminant (θ ι) j * Δ ((θ ι).powTwist j) = C * ρ ^ d :=
      h_cancel ((θ ι).powTwist j)
    have h_trivial : D.liftDeterminant 1 j * Δ 1 = C := by
      rw [liftDeterminant, mFoldTwist_one_pow]
      exact (h_cancel 1).trans (by simp [(div_ne_zero_iff.1 (h_ratio 1)).2])
    have hρ : ρ ≠ 0 := h_ratio ((θ ι).powTwist j)
    have h_eq : D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j =
        Δ ((θ ι).powTwist j) / Δ 1 * ρ⁻¹ ^ d := by
      rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
      field [hΔ_ne, pow_ne_zero d hρ]
    rw [h_eq, Pi.mul_apply, Pi.pow_apply]

#print axioms liftRate_le
#print axioms liftRate_scaled
#print axioms square_denominator
#print axioms square_lift_height
end New.Data
