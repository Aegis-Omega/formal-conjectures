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

public import FormalConjecturesUtil.AegisQ20.AegisFrameV1
public import FormalConjecturesUtil.AegisQ20.New.Reduction.PrimeSums
public import FormalConjecturesUtil.AegisQ20.New.Reduction.Data.Existence

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# From finite geometry to sparse arithmetic samples

The geometric cost is tested only at x = r⁴ + 1. The price, two place counts,
weight and secondary scale all belong to the same datum. We use the finite
identity and existence lemmas of Levent Alpöge (Anthropic readable edition,
`New.Reduction.PrimeSums` and `New.Reduction.Data.Existence`).
-/

namespace AegisOmega.Discrete.Lift
open New New.Data Finset Filter Real
noncomputable section
set_option maxHeartbeats 1800000

variable {P : Parameters} (D : Data P)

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

/-- Only the data at the chosen fourth-power nodes are consumed.
The assumed price is independent of the choice of auxiliary scales. -/
theorem samples_of_nodes
    (h : ∀ {P : Parameters} (D : Data P) (r : ℕ), D.natX = r^4+1 →
      D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)) : SparsePrice := by
  intro d hd hmod ε he he'
  let P : Parameters := ⟨18480,d,dvd_rfl,hd.out,by omega⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_data P he he')
  filter_upwards [eventually_ge_atTop N] with r hr
  have hn : N ≤ r^4+1 := le_trans (hr.trans (Nat.le_self_pow (by decide : 4 ≠ 0) r))
    (Nat.le_succ _)
  obtain ⟨D,hx,_,_,_,_,hy,hl⟩ := hN _ hn
  have hxx : D.x = (↑(r^4+1:ℕ):ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  have h1 := node_of_balance (ε:=ε) D (hxx.symm ▸ hy) (hxx.symm ▸ hl.2) (h D r hx)
  rw [hxx,Nat.cast_add,Nat.cast_one] at h1
  exact ⟨r^4,le_rfl,Nat.pow_le_pow_left (Nat.le_succ _) 4,h1⟩

#print axioms main_dominates
#print axioms node_of_balance
#print axioms samples_of_nodes

end
end AegisOmega.Discrete.Lift
