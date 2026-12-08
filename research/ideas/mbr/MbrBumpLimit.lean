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

import MbrPeriodicUnimodalLimit
import MbrBumpWeight

/-!
# MBR §8.12 for the concrete weight of `v4.py`

The unimodality hypotheses of `recentredTypeI_energy_unimodal_sharp` and
`recentredTypeI_energy_isLittleO_unimodal` hold for `bumpWeight lo hi` once `4 lo ≤ hi`.
So the recentred Type I energy with the `v4.py` weight satisfies the finite bound `576` and is
`o(X²)` when `lo ≥ X^{1/2+ε} U²`. Type II and `G_X` are untouched.
-/

namespace VortexIdeas.MbrPeriodic

open Finset Filter
open scoped Topology Asymptotics

/-- Finite energy bound for the `v4.py` weight. -/
theorem recentredTypeI_energy_bumpWeight (U X lo hi : ℕ)
    (hX : 2 ≤ X) (hlo : 0 < lo) (h4 : 4 * lo ≤ hi) (hhi : hi ≤ 2 * X) :
    recentredTypeIEnergy U X lo hi (fun d => Real.log (d : ℝ) * bumpWeight lo hi d) ≤
      576 * (U : ℝ) ^ 4 * (X : ℝ) ^ 3 * (Real.log (X : ℝ)) ^ 2 / (lo : ℝ) ^ 2 := by
  have hlh : lo < hi := by omega
  obtain ⟨hm, hw, hup, hdown⟩ := bumpWeight_unimodal hlo hlh h4
  exact recentredTypeI_energy_unimodal_sharp U X lo hi (bumpPeak lo hi) (bumpWeight lo hi)
    hX hlo (by omega) hhi hm hw hup hdown

/-- **`E(I') = o(X²)` for the `v4.py` weight**, for any cutoff families with
`4 lo ≤ hi ≤ 2X` and `lo ≥ X^{1/2+ε} U²` eventually. -/
theorem recentredTypeI_energy_isLittleO_bumpWeight
    (U lo hi : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ X in atTop, 0 < lo X ∧ 4 * lo X ≤ hi X ∧ hi X ≤ 2 * X ∧
      (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U X : ℝ) ^ 2 ≤ (lo X : ℝ)) :
    (fun X : ℕ => recentredTypeIEnergy (U X) X (lo X) (hi X)
      (fun d => Real.log (d : ℝ) * bumpWeight (lo X) (hi X) d)) =o[atTop]
        (fun X : ℕ => (X : ℝ) ^ 2) := by
  apply recentredTypeI_energy_isLittleO_unimodal U lo hi (fun X => bumpPeak (lo X) (hi X))
    (fun X => bumpWeight (lo X) (hi X)) ε hε
  filter_upwards [h, eventually_ge_atTop 2] with X hX h2
  obtain ⟨h0, h4, hhi, hscale⟩ := hX
  obtain ⟨hm, hw, hup, hdown⟩ := bumpWeight_unimodal h0 (by omega) h4
  exact ⟨h2, h0, by omega, hhi, hm, hw, hup, hdown, hscale⟩

#print axioms recentredTypeI_energy_bumpWeight
#print axioms recentredTypeI_energy_isLittleO_bumpWeight

end VortexIdeas.MbrPeriodic
