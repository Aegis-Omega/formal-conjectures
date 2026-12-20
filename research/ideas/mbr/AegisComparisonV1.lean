import AegisPlacesV1
import New.Reduction.ShortAndEnough
import New.Determinant.Twist.LongForms

/-!
# A fourth-power cost at the actual arithmetic places

The unconditional short-form, index, spanning and long-form estimates are
Alpöge's theorems A, B and C in the Anthropic readable edition. The
comparison below starts with those four inputs. The dimension and index
are left at their observed values. The proof never invokes the published
main inequality or a theorem about the location of zeros.
-/

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Module Real
noncomputable section
set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {P : Parameters} (D : Data P)

/-- The charge for all selected images, including the unused rank.
This also bounds the actual signed remainder. -/
theorem comparison :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + D.errorUnit * D.logB) ≤
          D.targetDim * charge D.errorUnit D.logB ∧
      D.m * D.totalRemainder ≤ charge D.errorUnit D.logB ∧
      D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB) := by
  obtain ⟨hN,t,hi,hf⟩ := D.enough_forms
  let price : ℝ := D.mainAmount - D.m * D.totalRemainder + D.errorUnit * D.logB
  let short : Set D.ramifiedSourceForms :=
    {v ∈ D.integralRamified | ∀ (i : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare i v)).normSqAt σ ≤ exp price}
  have hL : 40 ≤ D.logB := D.le_of_hasLogBound
  have hu : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
  have he : D.errorUnit * D.logB = D.f * D.a * D.logB ^ 4 := by
    unfold errorUnit
    ring
  have hs : Submodule.span ℂ short = ⊤ := by
    unfold short price
    rw [he]
    exact D.span_short_integralRamified_eq_top
  let τ := (1 - 4 / D.b ^ 2) * D.targetDim
  have ht : 0 < τ := by
    have h : 4 / D.b ^ 2 ≤ 2⁻¹ := D.le_of_hasLogBound
    exact mul_pos (by linarith only [h]) (Nat.cast_pos.mpr hN)
  let n := finrank ℂ ↥(⨆ i ∈ t, (D.normalizedPoincare i).range)
  have hn : 0 < n := Nat.cast_pos.mp (ht.trans_le hf)
  have hn' : n ≤ D.targetDim := Submodule.finrank_le _
  refine ⟨n,hn,hn',?_⟩
  refine @frame_cost ↥D.ramifiedSourceForms ↥D.targetForms D.chosenGL
    (Module.addCommMonoidToAddCommGroup ℂ) (Module.addCommMonoidToAddCommGroup ℂ) _ _ _
    D.normalizedPoincare t short hs D.m D.totalRemainder D.mainAmount D.logB D.errorUnit
    (#t * (finrank ℂ ↥D.ramifiedSourceForms : ℝ)) τ ht hf hu hL (main_dominates D) hi ?_
  intro k u hfree hlarge hmem
  have hindex := D.indexLe_normalizedPoincare t (y:=u) (by
    intro j
    obtain ⟨i,hj,v,hv,e⟩ := hmem j
    exact ⟨i,hj,v,hv.1,e⟩)
  have hcov : D.targetLattice.CovolumeLe u (k * price) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun j σ => ?_
    obtain ⟨i,_,v,hv,e⟩ := hmem j
    rw [New.Data.normSqAt_targetLattice, ← e]
    exact hv.2 i σ
  have hlong := New.Data.integral_forms_long (D := D) hfree hlarge hindex hcov
  rw [← he] at hlong
  exact hlong

theorem fourth_power_cost : D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB) := by
  obtain ⟨_,_,_,_,_,h⟩ := comparison D
  exact h

#print axioms comparison
#print axioms fourth_power_cost

end
end AegisOmega.Discrete.Lift
