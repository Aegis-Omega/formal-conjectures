import AegisSquareCoverV1
import AegisSquareChainV1
import AegisFrameV1

/-!
# One signed inequality on the actual arithmetic data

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

/-- Keep the credit for missing dimensions. The short images pay five
units, the lower volume pays twenty-two and the index pays 248. -/
theorem sixth_balance :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.squareUnit) ≤
          D.targetDim * (275 * D.squareUnit) := by
  obtain ⟨t,hi,hf⟩ := D.square_cover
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

theorem sixth_cost : D.m * D.totalRemainder ≤ 275 * (D.f * D.a * (D.logB * Real.exp (Real.log D.logB / 6))) := by
  obtain ⟨k,hk,hn,hbal⟩ := sixth_balance D
  have hn' : (k:ℝ) ≤ D.targetDim := by exact_mod_cast hn
  have hh : 275 * D.squareUnit ≤ D.mainAmount :=
    le_trans (show 275 * D.squareUnit ≤ D.x^4 * D.f * D.a by
      unfold squareUnit
      exact D.le_of_hasLogBound) D.le_mainAmount
  have hL : 0 < D.logB := HasLogBound.pos D
  have hu : 0 ≤ D.squareUnit := by unfold squareUnit; positivity
  have hc : 275 * D.squareUnit ≤ D.mainAmount + 5 * D.squareUnit := by
    linarith only [hh,hu]
  change D.m * D.totalRemainder ≤ 275 * D.squareUnit
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith only [hbal,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hn')]

#print axioms sixth_balance
#print axioms sixth_cost
end
end AegisOmega.Discrete.Lift
