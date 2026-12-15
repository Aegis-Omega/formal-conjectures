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
/- This file was copied from openai/math (lean/OAI) and was modified. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Accumulating cost estimates on views
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-- Iterate a price inequality for joining a single view. -/
public theorem price_join_le_add {S X : Type} {I R : Type*} [Fintype I]
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    (f : View S X → R) (V : View S X) (u : I → View S X) (cost : I → R)
    (h : ∀ W ≥ V, ∀ i, f (W ⊔ u i) ≤ f W + cost i) :
    f (V ⊔ join u) ≤ f V + ∑ i, cost i := by
  classical
  rw [join_eq_sup]
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_comm (u i), ← sup_assoc, Finset.sum_insert hi,
      add_comm (cost i), ← add_assoc]
    exact (h _ le_sup_left i).trans (add_le_add_left ih _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
