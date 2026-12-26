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

public import FormalConjecturesUtil.AegisQ20.AegisGoodCoverV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareMapV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The two-log cover of the actual ramified space

The ramification step is adapted from AEGIS AegisSquareCoverV1 and
New/Reduction/ShortAndEnough.lean in Levent Alpöge's proof, readable edition
by Anthropic, PBC, Apache-2.0, 72fead102f663d5c7a407964a13dc0cf9d977207.
-/
noncomputable section
namespace New.Data
open Finset Module Real Submodule
variable {P : Parameters} (D : Data P)

/-- Transfer to the ramified family without changing the price C.
Its rank loss is paid out of the fixed reserve of good_cover_at. -/
theorem square_cover_at {C : ℝ} (hC : 0 ≤ C) (hmax : C ≤ 2 * D.logB) :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ C * D.targetDim ∧
      (1 - 4 / exp C) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.squarePoincare s).range) := by
  obtain ⟨t,ht,hs⟩ := D.good_cover_at hC hmax
  refine ⟨t,ht,?_⟩
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      (D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm :=
    le_trans (show (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
        D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm from
      by linarith [D.le_finrank_ramifiedSourceForms])
      (mul_le_mul_of_nonneg_right D.f_div_N_sub_one_le (by positivity))
  have hz : (D.b ^ 8)⁻¹ * (2 * D.logB) ≤ 1 / (4 * D.b ^ 2) := D.le_of_hasLogBound
  have loss : #t * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      1 / (4 * D.b ^ 2) * D.targetDim := by
    calc
      _ ≤ #t * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) :=
        mul_le_mul_of_nonneg_left h_codim (by positivity)
      _ ≤ (D.b ^ 8)⁻¹ * (2 * D.logB * D.targetDim) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_right hmax
          (Nat.cast_nonneg _))) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hz (by positivity)
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_squarePoincare s]
  linarith only [hs, loss, finrank_biSup_range_le D.goodPoincare t D.ramifiedSourceForms]

theorem two_log_square_cover :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ 2 * D.logB * D.targetDim ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.squarePoincare s).range) := by
  have hp : 0 < D.logB := HasLogBound.pos D
  have hscale : exp (2 * D.logB) = D.b ^ 2 := by rw [two_mul, exp_add]; exact (sq _).symm
  simpa only [hscale] using D.square_cover_at (C := 2 * D.logB) (by positivity) le_rfl

#print axioms square_cover_at
#print axioms two_log_square_cover
end New.Data
end
