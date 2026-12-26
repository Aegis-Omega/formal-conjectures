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

import AegisFrameV1
import AegisNodeSamplesV1
import New.Reduction.PrimeSums

/-!
# From finite geometry to sparse arithmetic samples

The geometric cost is tested only at x = r⁴ + 1. The price, two place counts,
weight and secondary scale all belong to the same datum. The finite
identity is due to Levent Alpöge (Anthropic readable edition,
`New.Reduction.PrimeSums`).
-/

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Filter Real
noncomputable section
set_option maxHeartbeats 1800000

variable {P : Parameters} (D : Data P)

theorem logB_ge_forty : 40 ≤ D.logB := D.le_of_hasLogBound

theorem main_dominates : 44 * (D.errorUnit * D.logB) ≤ D.mainAmount := by
  exact le_trans (show 44 * (D.errorUnit * D.logB) ≤ D.x ^ 4 * D.f * D.a from
    D.le_of_hasLogBound) D.le_mainAmount

/-- Divide by the actual long order. The sign of the second prime
remainder is retained until after this division. -/
theorem node_of_balance {ε : ℝ}
    (hy : D.x ^ (ε/6) - 1 ≤ D.logX₁) (hl : D.logB ≤ D.x ^ ε + 1)
    (h : D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)) :
    Paid P.d P.q₀ ε D.x := by
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) hL.le
  refine ⟨D.logX₁,#D.aPlaces,#D.bPlaces,D.m,D.logB,hy,hA.le,hB,hm,hL.le,hl,hcard,?_⟩
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,errorUnit,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

/-- The parameters consumed by `SparsePrice`. -/
def sparseParameters (d : ℕ) [hd : Fact d.Prime] (hmod : d % 18480 = 9239) :
    Parameters := ⟨18480,d,dvd_rfl,hd.out,by omega⟩

/-- A single datum at each sufficiently large fourth-power node carries
both auxiliary-scale bounds and its price. -/
def SelectedNodePrice : Prop :=
  ∀ (d : ℕ) [Fact d.Prime] (hmod : d % 18480 = 9239),
    ∀ ε : ℝ, 0 < ε → ε < 1/100 →
      ∀ᶠ r : ℕ in atTop, ∃ D : Data (sparseParameters d hmod),
        D.natX = r^4+1 ∧
        D.x ^ (ε/6) - 1 ≤ D.logX₁ ∧ D.logB ≤ D.x ^ ε + 1 ∧
        D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)

/-- Only the jointly bounded and priced datum at each chosen node is used. -/
theorem samples_of_nodes (h : SelectedNodePrice) : SparsePrice := by
  apply sparse_of_paid_nodes
  intro d hd hmod ε he he'
  filter_upwards [h d hmod ε he he'] with r hr
  obtain ⟨D,hx,hy,hl,hprice⟩ := hr
  have hxx : D.x = (↑(r^4+1:ℕ):ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  have h1 := node_of_balance (ε:=ε) D hy hl hprice
  rw [hxx] at h1
  exact h1

#print axioms logB_ge_forty
#print axioms main_dominates
#print axioms node_of_balance
#print axioms samples_of_nodes

end
end AegisOmega.Discrete.Lift

