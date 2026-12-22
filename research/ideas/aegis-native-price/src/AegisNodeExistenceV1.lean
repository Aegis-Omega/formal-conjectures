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

import AegisPlacesV1
import New.Reduction.Data.Existence

/-!
# Large selected nodes

The datum and its two auxiliary bounds come from the same witness in
`New.eventually_exists_data`, due to Levent Alpöge in the Anthropic
readable edition pinned by `AEGIS1912/PINS.json`.
Its intrinsic admissibility bounds imply `40 ≤ D.logB`.
-/

namespace AegisOmega.Discrete.Lift
open New Filter Real
noncomputable section

theorem eventually_exists_large_node (P : Parameters) {ε : ℝ}
    (he : 0 < ε) (he' : ε < 1/100) :
    ∀ᶠ r : ℕ in atTop, ∃ D : Data P,
      D.natX = r^4+1 ∧
      D.x ^ (ε/6) - 1 ≤ D.logX₁ ∧ D.logB ≤ D.x ^ ε + 1 ∧
      40 ≤ D.logB := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_exists_data P he he')
  filter_upwards [eventually_ge_atTop N] with r hn
  have hr : r ≤ r^4+1 :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) r).trans (Nat.le_succ _)
  obtain ⟨D,hx,_,_,_,_,hy,hl⟩ := hN _ (hn.trans hr)
  have hxx : D.x = (↑(r^4+1:ℕ):ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  exact ⟨D,hx,hxx.symm ▸ hy,hxx.symm ▸ hl.2,logB_ge_forty D⟩

#print axioms eventually_exists_large_node

end
end AegisOmega.Discrete.Lift
