import AegisSpreadV1
import AegisSquareMapV1

/-!
# A four-log cover of the actual ramified space

Uses the ramification step of New/Reduction/ShortAndEnough.lean in
Levent Alpöge's proof, readable edition by Anthropic, PBC, Apache-2.0,
72fead102f663d5c7a407964a13dc0cf9d977207. The cover, cost and
normalization are now simultaneous on the full source dimension.
-/
noncomputable section
namespace New.Data
open Finset Module Real Submodule
variable {P : Parameters} (D : Data P)

theorem square_cover :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ 4 * D.logB * D.targetDim ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.squarePoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have hp : 0 < D.logB := HasLogBound.pos D
  have hη : 3 / 2 * (8 * D.b ^ 2)⁻¹ ≤ 1/32 := D.le_of_hasLogBound
  obtain ⟨t,ht,hs⟩ := D.isSpread_goodPoincare.affine_cover D.targetDim_pos
    (by positivity) hη hp.le
  refine ⟨t,ht,?_⟩
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      (D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm :=
    le_trans (show (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
        D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm from
      by linarith [D.le_finrank_ramifiedSourceForms])
      (mul_le_mul_of_nonneg_right D.f_div_N_sub_one_le (by positivity))
  have hz : (D.b ^ 8)⁻¹ * (4 * D.logB) ≤ 1 / (4 * D.b ^ 2) := D.le_of_hasLogBound
  have loss : #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      1 / (4 * D.b ^ 2) * D.targetDim := by
    calc
      _ ≤ #t * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) :=
        mul_le_mul_of_nonneg_left h_codim (by positivity)
      _ ≤ (D.b ^ 8)⁻¹ * (4 * D.logB * D.targetDim) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  have coeff : (1 - 4 / D.b ^ 2) + 1 / (4 * D.b ^ 2) ≤
      1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / D.b^2 := by
    have hb : 0 < D.b := HasLogBound.pos D
    field_simp
    linarith only
  have hadd := mul_le_mul_of_nonneg_right coeff (Nat.cast_nonneg (α:=ℝ) D.targetDim)
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_squarePoincare s]
  have hfull : (1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / D.b^2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := hs
  linarith only [hfull,hadd,loss,finrank_biSup_range_le D.goodPoincare t D.ramifiedSourceForms]

#print axioms square_cover
end New.Data
end
