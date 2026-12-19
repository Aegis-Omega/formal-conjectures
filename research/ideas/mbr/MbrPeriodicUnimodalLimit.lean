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

import MbrPeriodicAsymptotic
import MbrPeriodicWeight

/-!
# MBR: little-o for discrete unimodal weights

The variation hypothesis is discharged by an exact telescoping identity.
The family of peaks, cutoffs, and weights can vary with height.
-/

namespace VortexIdeas.MbrPeriodic
open Finset Filter
open scoped Topology Asymptotics

theorem recentredTypeI_energy_isLittleO_unimodal
    (U lo hi peak : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (h : ∀ᶠ X in atTop, 2 ≤ X ∧ 0 < lo X ∧ lo X ≤ 2 * X ∧ hi X ≤ 2 * X ∧
      peak X ∈ Ioc (lo X) (hi X) ∧
      (∀ d ∈ Ioc (lo X) (hi X), 0 ≤ w X d ∧ w X d ≤ 1) ∧
      (∀ d ∈ Ioc (lo X) (peak X - 1), w X d ≤ w X (d + 1)) ∧
      (∀ d ∈ Ioc (peak X - 1) (hi X - 1), w X (d + 1) ≤ w X d) ∧
      (X : ℝ) ^ ((1 : ℝ) / 2 + ε) * (U X : ℝ) ^ 2 ≤ (lo X : ℝ)) :
    (fun X : ℕ => recentredTypeIEnergy (U X) X (lo X) (hi X)
      (fun d => Real.log (d : ℝ) * w X d)) =o[atTop] (fun X : ℕ => (X : ℝ) ^ 2) := by
  apply recentredTypeI_energy_isLittleO U lo hi w ε hε
  filter_upwards [h] with X hX
  rcases hX with ⟨h2, h0, h1, hhi, hm, hw, hup, hdown, hscale⟩
  refine ⟨h2, h0, h1, hhi, ?_,
    sectorVariation_unimodal_le_two (w X) (lo X) (hi X) (peak X) hm hw hup hdown, hscale⟩
  intro d hd
  rw [abs_of_nonneg (hw d hd).1]
  exact (hw d hd).2

#print axioms recentredTypeI_energy_isLittleO_unimodal

end VortexIdeas.MbrPeriodic
