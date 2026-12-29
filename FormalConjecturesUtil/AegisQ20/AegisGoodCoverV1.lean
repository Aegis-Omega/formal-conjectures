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

public import FormalConjecturesUtil.AegisQ20.AegisWeightedCoverV1
public import FormalConjecturesUtil.AegisQ20.New.Spanning.SecondMoment.SpanningTheorem

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Apply the two-projection bound to the actual good Poincaré translates

Coordinates and the unitary action below follow New/Data in the readable edition
of Levent Alpöge's proof by Anthropic, PBC (Apache-2.0), commit
72fead102f663d5c7a407964a13dc0cf9d977207,
New/Spanning/SecondMoment/SpanningTheorem.lean. Retain the two input errors
5 b⁻⁴ and 9 b⁻⁴ up to the weighted estimate.
-/

noncomputable section
namespace New.Data
open Module Submodule Filling Fintype
open AegisOmega.Weighted

variable {P : Parameters} (D : Data P)

theorem weighted_goodPoincare :
    Spreads D.goodPoincare (1 - 1 / (2 * D.b)) (3 / 2 * D.b * (9 / D.b ^ 4)) := by
  have : Fintype D.chosenGL := .ofFinite D.chosenGL
  let ρ : Representation ℂ D.chosenGL (D.principalForms (D.spaceY 0)) := D.principalRep (D.spaceY 0)
  have h_unitary (s : D.chosenGL) (x y : D.principalForms (D.spaceY 0)) :
      inner ℂ (ρ s x) (ρ s y) = inner ℂ x y := Space.inner_formRep ..
  have h_comm (s : D.chosenGL) : Commute (ρ.asAlgebraHom D.e₀) (ρ s) := by
    simpa using ((D.isCentralProj_e₀.2.commute (.single s 1)).map ρ.asAlgebraHom).symm
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have h_isom : IsNearIsometry (ρ.asAlgebraHom D.e₀ ∘ₗ D.scaledPoincare) (9 / D.b ^ 4) := by
    apply D.isNearIsometry_e₀_comp_scaledPoincare.mono
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h_moment : finrank ℂ (ρ.asAlgebraHom D.e₀).range *
      ∑ s : D.chosenGL,
        hilbertSchmidtNorm (D.scaledPoincare.adjoint ∘ₗ ρ s ∘ₗ D.scaledPoincare) ^ 2 ≤
      card D.chosenGL * ((1 + 9 / D.b ^ 4) *
        finrank ℂ (EuclideanSpace ℂ (D.filling.Classes × D.filling.BesselCoord)) ^ 2) := by
    rw [finrank_source_eq_sourceDim]
    exact D.targetDim_mul_sum_hilbertSchmidtNorm_sq_le
  intro F α
  obtain ⟨s, hs⟩ := spreads_of_moment h_unitary
    (D.isCentralProj_e₀.isSymmetricProjection h_unitary) h_comm (by positivity)
    h_isom h_moment hb F
  refine ⟨s, ?_⟩
  rwa [D.comap_scaledPoincare_eq_comap_goodPoincare s F,
    (D.sourceFormCoords.symm.ofSubmodule' _).finrank_eq,
    ← D.sourceFormCoords.finrank_eq] at hs

open Finset Real

/-- Any cover price up to two logs. Keep the ramification reserve on its
own scale, even when the residual rank is much larger than this reserve. -/
theorem good_cover_at {C : ℝ} (hC : 0 ≤ C) (hmax : C ≤ 2 * D.logB) :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ C * D.targetDim ∧
      (1 - 4 / exp C + 1 / (4 * D.b ^ 2)) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have hb : 0 < D.b := HasLogBound.pos D
  have hb' : 108 ≤ D.b := D.le_of_hasLogBound
  have ha : 1 / 2 ≤ 1 - 1 / D.b := by
    have : 1 / D.b ≤ 1 / 2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    linarith
  have he : 1 - 1 / D.b + 3 / 2 * D.b * (9 / D.b ^ 4) ≤ 1 - 1 / (2 * D.b) := by
    field_simp
    nlinarith only [hb']
  have hc : C * (1 - (1 - 1 / D.b)) ≤ 1 / 10 := by
    rw [sub_sub_cancel]
    have h : 2 * D.logB * (1 / D.b) ≤ 1 / 10 := D.le_of_hasLogBound
    exact (mul_le_mul_of_nonneg_right hmax (by positivity)).trans h
  obtain ⟨t,ht,hs⟩ := D.weighted_goodPoincare.cover D.finrank_targetForms_ne_zero.pos
    (by positivity) ha he hC hc
  refine ⟨t,ht,?_⟩
  have hscale : exp (2 * D.logB) = D.b ^ 2 := by rw [two_mul, exp_add]; exact (sq _).symm
  have hinv : 1 / D.b ^ 2 ≤ 1 / exp C :=
    one_div_le_one_div_of_le (exp_pos C) ((exp_le_exp.mpr hmax).trans_eq hscale)
  have hrem : 1 / (4 * D.b ^ 2) + 2 * (3 / 2 * D.b * (9 / D.b ^ 4)) ≤
      (2 / 3) * (1 / D.b ^ 2) := by
    field_simp
    linarith only [hb']
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) D.targetDim)) hs
  have budget := hrem.trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
  rw [div_eq_mul_inv (4 : ℝ) (exp C), div_eq_mul_inv ((10 : ℝ)/3) (exp C)]
  rw [one_div (exp C)] at budget
  linarith only [budget]

/-- The price uses the dimension of the entire source. Reserve 1/(4b²) for
passing to ramified vectors. -/
theorem two_log_good_cover :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ 2 * D.logB * D.targetDim ∧
      (1 - 4 / D.b ^ 2 + 1 / (4 * D.b ^ 2)) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := by
  have hp : 0 < D.logB := HasLogBound.pos D
  have hscale : exp (2 * D.logB) = D.b ^ 2 := by rw [two_mul, exp_add]; exact (sq _).symm
  simpa only [hscale] using D.good_cover_at (C := 2 * D.logB) (by positivity) le_rfl

#print axioms good_cover_at
end New.Data
