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

public import FormalConjecturesUtil.AegisQ20.AegisWeightedCostV1
public import FormalConjecturesUtil.AegisQ20.AegisScaleSixthV1
public import FormalConjecturesUtil.AegisQ20.New.Reduction.PrimeSums

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Signed estimate with the two-log cover

Adapted from AEGIS2012/dense/proof/AegisSixthSamplesV1.lean at 8db0e426.

We carry it all the way to primeRemainder without reverting to a higher-power
premise. Epsilon is held fixed before the data are selected.
The existence lemma and the finite prime identity are from Levent Alpöge,
readable edition by Anthropic. See the common AegisPriceV1 for the PNT
bound on the second scale.
-/

noncomputable section
namespace AegisOmega.Discrete.Lift
open Finset Module Filter New New.Data Real
set_option synthInstance.maxHeartbeats 200000

theorem weighted_places {P : Parameters} (D : Data P) :
    (D.m:ℝ) * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x -
        primeRemainder P.d P.q₀ (exp D.logX₁)) +
        #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
    151 * ((#D.aPlaces : ℝ) * (P.q₀.totient:ℝ) * (D.logB * (D.logX₁ + Real.exp 1000))) := by
  have h := weighted_cost D
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

theorem weighted_scaled {P : Parameters} (D : Data P)
    (hU : D.x * primeRemainder P.d P.q₀ (exp D.logX₁) ≤ 1)
    (hV : -(D.x * primeRemainder P.d 1 (exp D.logX₁)) ≤ 1) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      151 * (P.q₀.totient:ℝ) * (D.logB^2*(D.logX₁ + Real.exp 1000)) * √D.x + (1 + D.logB) := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) hL.le
  -- Reuse the old scaling lemma with an exact rational rescaling of Z.
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hZ : 0 ≤ (151/275:ℝ) * (D.logX₁ + Real.exp 1000) := by positivity
  have hh := normalize_sixth _ hA.le hB (HasLogBound.pos D) hL.le hZ
    (Nat.cast_nonneg P.q₀.totient) hcard hm hU hV
    (R := primeRemainder P.d P.q₀ D.x) (by
      apply (weighted_places D).trans
      exact le_of_eq (by ring))
  exact hh.trans (le_of_eq (by ring))

#print axioms weighted_places
#print axioms weighted_scaled

end AegisOmega.Discrete.Lift
end
