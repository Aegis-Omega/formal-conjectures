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

public import FormalConjecturesUtil.AegisQ20.AegisTwoLogV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareChainV1
public import FormalConjecturesUtil.AegisQ20.AegisFrameV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Price of the two-log cover on the signed remainder

Modified from AEGIS2012/dense/proof/AegisSixthV1.lean at 8db0e426.

The same calibrated map pays the lattice index and provides the short images.
The estimate only uses the signed sum. The geometric setup, prime estimates
and twist construction are from Levent Alpöge, Anthropic readable edition.
This file does not import the old comparison or any terminal RH theorem.
-/

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Module Real
noncomputable section
set_option synthInstance.maxHeartbeats 200000

variable {P : Parameters} (D : Data P)

/-- Any actual cover at price C log b transfers to the signed bill. The
coefficient 27 is unchanged. Each unit in C contributes 2 × 31. -/
theorem balance_of_cover {C : ℝ} {t : Finset D.chosenGL}
    (hi : #t * (finrank ℂ D.SourceForm : ℝ) ≤ C * D.logB * D.targetDim)
    (hf : (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.squarePoincare s).range)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.squareUnit) ≤
          D.targetDim * ((27 + 62 * C) * D.squareUnit) := by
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
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hbill := mul_le_mul_of_nonneg_right hi (show 0 ≤ (31 * (D.f * D.a) * (D.logX₁ + Real.exp 1000)) by positivity)
  unfold price at hlong
  unfold squareUnit at hlong ⊢
  linarith only [hbill,hlong]

theorem weighted_balance :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.squareUnit) ≤
          D.targetDim * (151 * D.squareUnit) := by
  obtain ⟨t,hi,hf⟩ := D.two_log_square_cover
  simpa only [show (27 + 62 * 2 : ℝ) = 151 by norm_num] using balance_of_cover D hi hf

theorem weighted_cost : D.m * D.totalRemainder ≤ 151 * (D.f * D.a * (D.logB * (D.logX₁ + Real.exp 1000))) := by
  obtain ⟨k,hk,hn,hbal⟩ := weighted_balance D
  have hn' : (k:ℝ) ≤ D.targetDim := by exact_mod_cast hn
  have hh : 151 * D.squareUnit ≤ D.mainAmount :=
    le_trans (show 151 * D.squareUnit ≤ D.x^4 * D.f * D.a by
      unfold squareUnit
      exact D.le_of_hasLogBound) D.le_mainAmount
  have hL : 0 < D.logB := HasLogBound.pos D
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hu : 0 ≤ D.squareUnit := by unfold squareUnit; positivity
  have hc : 151 * D.squareUnit ≤ D.mainAmount + 5 * D.squareUnit := by
    linarith only [hh,hu]
  change D.m * D.totalRemainder ≤ 151 * D.squareUnit
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith only [hbal,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hn')]

#print axioms weighted_balance
#print axioms weighted_cost
end
end AegisOmega.Discrete.Lift
