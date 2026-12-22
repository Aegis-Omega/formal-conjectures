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

import AegisPriceV1

/-!
# Sparse samples from paid fourth-power nodes

The paid node at `r^4+1` supplies the witness `r^4` for the corresponding
fourth-power interval.
-/

namespace AegisOmega.Discrete.Lift
open Filter

def PaidNodes : Prop :=
  ∀ (d : ℕ) [Fact d.Prime], d % 18480 = 9239 →
    ∀ ε : ℝ, 0 < ε → ε < 1/100 →
      ∀ᶠ r : ℕ in atTop, Paid d 18480 ε (↑(r^4+1:ℕ):ℝ)

theorem sparse_of_paid_nodes (h : PaidNodes) : SparsePrice := by
  intro d hd hmod ε he he'
  filter_upwards [h d hmod ε he he'] with r hpaid
  refine ⟨r^4,le_rfl,Nat.pow_le_pow_left (Nat.le_succ _) 4,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one] using hpaid

#print axioms sparse_of_paid_nodes

end AegisOmega.Discrete.Lift
