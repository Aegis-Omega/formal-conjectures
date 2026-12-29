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

import AegisSixthV1

/-! Codimension budget of the square cover (local test, not part of any package). -/
noncomputable section
namespace New
open Module Finset Submodule

/-- Abstract transfer: a cover of cost `A` and spanning defect `ε` survives restriction to a
subspace of relative codimension at most `κ`, losing `κ A` in the coefficient `c`. -/
theorem cover_transfer {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (B : Θ → V →ₗ[ℂ] W) (t : Finset Θ) (U : Submodule ℂ V) {A c κ dT : ℝ}
    (hA : #t * (finrank ℂ V : ℝ) ≤ A * dT)
    (hspan : c * dT ≤ finrank ℂ ↥(⨆ s ∈ t, LinearMap.range (B s)))
    (hκ : (finrank ℂ V - finrank ℂ U : ℝ) ≤ κ * finrank ℂ V) (hκ0 : 0 ≤ κ) :
    (c - κ * A) * dT ≤ finrank ℂ ↥(⨆ s ∈ t, U.map (B s)) := by
  have h := finrank_biSup_range_le B t U
  have ht : (0:ℝ) ≤ #t := Nat.cast_nonneg _
  have h1 : (#t:ℝ) * (finrank ℂ V - finrank ℂ U : ℝ) ≤ κ * (A * dT) := by
    calc _ ≤ (#t:ℝ) * (κ * finrank ℂ V) := mul_le_mul_of_nonneg_left hκ ht
      _ = κ * (#t * finrank ℂ V) := by ring
      _ ≤ κ * (A * dT) := mul_le_mul_of_nonneg_left hA hκ0
  nlinarith [h, h1, hspan]

namespace Data
variable {P : Parameters} (D : Data P)

/-- `square_cover` with the level hypothesis replaced by the codimension budget it actually uses:
`f/(N-1) · 4 log b ≤ 7/(24 b²)` instead of `f/(N-1) ≤ b⁻⁸` (which Data gets from `N ≥ b⁹+1`). -/
theorem square_cover_of_codim
    (hκ : D.f / (D.N - 1 : ℝ) * (4 * D.logB) ≤ 7 / (24 * D.b ^ 2)) :
    ∃ t : Finset D.chosenGL,
      #t * (finrank ℂ D.SourceForm : ℝ) ≤ 4 * D.logB * D.targetDim ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.squarePoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have hp : 0 < D.logB := HasLogBound.pos D
  have hb : 0 < D.b := HasLogBound.pos D
  have hη : 3 / 2 * (8 * D.b ^ 2)⁻¹ ≤ 1/32 := D.le_of_hasLogBound
  obtain ⟨t,ht,hs⟩ := D.isSpread_goodPoincare.affine_cover D.targetDim_pos
    (by positivity) hη hp.le
  refine ⟨t,ht,?_⟩
  have hcod : (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
      D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm := by
    linarith [D.le_finrank_ramifiedSourceForms]
  have hN1 : (1:ℝ) ≤ D.N := by
    exact_mod_cast (D.prime_of_mem_smallNonsplitPrimes_union
      (mem_union_right _ (mem_singleton_self _))).one_lt.le
  have hκ0 : 0 ≤ D.f / (D.N - 1 : ℝ) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hfull : (1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / (Real.exp D.logB)^2) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := hs
  have key : ((1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / (Real.exp D.logB)^2)
      - D.f / (D.N - 1 : ℝ) * (4 * D.logB)) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, D.ramifiedSourceForms.map (D.goodPoincare s)) := by
    have ht0 : (0:ℝ) ≤ #t := Nat.cast_nonneg _
    have h1 : (#t:ℝ) * (finrank ℂ D.SourceForm - finrank ℂ D.ramifiedSourceForms : ℝ) ≤
        D.f / (D.N - 1 : ℝ) * (4 * D.logB * D.targetDim) := by
      calc _ ≤ (#t:ℝ) * (D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm) :=
            mul_le_mul_of_nonneg_left hcod ht0
        _ = D.f / (D.N - 1 : ℝ) * (#t * finrank ℂ D.SourceForm) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ht hκ0
    linarith only [hfull, h1, finrank_biSup_range_le (Θ := D.chosenGL) (V := ↥D.SourceForm) (W := ↥D.targetForms) D.goodPoincare t D.ramifiedSourceForms]
  rw [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_squarePoincare s]
  have hdT : (0:ℝ) ≤ D.targetDim := Nat.cast_nonneg _
  have coeff : 1 - 4 / D.b ^ 2 ≤
      1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / (Real.exp D.logB)^2
        - D.f / (D.N - 1 : ℝ) * (4 * D.logB) := by
    have he : Real.exp D.logB = D.b := rfl
    rw [he]
    have : (1:ℝ) - 4 / D.b ^ 2 + 7 / (24 * D.b ^ 2) =
        1 - 2 * (3 / 2 * (8 * D.b ^ 2)⁻¹) - 10/3 / D.b^2 := by field_simp; ring
    linarith only [this, hκ]
  exact le_trans (mul_le_mul_of_nonneg_right coeff hdT) key

end Data
end New

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Module Real
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} (D : Data P)

theorem sixth_balance_of_codim
    (hκ : D.f / (D.N - 1 : ℝ) * (4 * D.logB) ≤ 7 / (24 * D.b ^ 2)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.squareUnit) ≤
          D.targetDim * (275 * D.squareUnit) := by
  obtain ⟨t,hi,hf⟩ := D.square_cover_of_codim hκ
  let price : ℝ := D.mainAmount - D.m * D.totalRemainder + 5 * D.squareUnit
  let short : Set D.ramifiedSourceForms :=
    {v ∈ D.integralRamified | ∀ (i : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.squarePoincare i v)).normSqAt σ ≤ exp price}
  have hs : Submodule.span ℂ short = ⊤ := D.square_span
  let τ := (1 - 4 / D.b ^ 2) * D.targetDim
  have ht : 0 < τ := by
    have h : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    exact mul_pos (by linarith only [h]) (Nat.cast_pos.mpr D.targetDim_pos)
  obtain ⟨k,u,he,hfree,hn,hmem⟩ :=
    @pick_images ↥D.ramifiedSourceForms ↥D.targetForms D.chosenGL
      (Module.addCommMonoidToAddCommGroup ℂ) (Module.addCommMonoidToAddCommGroup ℂ)
      _ _ _ D.squarePoincare t short hs
  rw [← he] at hf
  have hlarge : τ ≤ (k:ℝ) := hf
  refine ⟨k,Nat.cast_pos.mp (ht.trans_le hlarge),?_,?_⟩
  · change k ≤ finrank ℂ ↥D.targetForms
    exact_mod_cast hn
  have hindex := D.indexLe_many_square t (y:=u) (by
    intro j
    obtain ⟨i,hj,v,hv,e⟩ := hmem j
    exact ⟨i,hj,v,hv.1,e⟩)
  have hcov : D.targetLattice.CovolumeLe u (k * price) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun j σ => ?_
    obtain ⟨i,_,v,hv,e⟩ := hmem j
    rw [New.Data.normSqAt_targetLattice, ← e]
    exact hv.2 i σ
  have hlong := New.Data.square_long (D := D) hfree hlarge hindex hcov
  have hbill := mul_le_mul_of_nonneg_right hi (show 0 ≤ (31 * (D.f * D.a) * Real.exp (Real.log D.logB / 6)) by positivity)
  unfold price at hlong
  unfold squareUnit at hlong ⊢
  linarith only [hbill,hlong]

end AegisOmega.Discrete.Lift

#print axioms New.Data.square_cover_of_codim
#print axioms AegisOmega.Discrete.Lift.sixth_balance_of_codim
