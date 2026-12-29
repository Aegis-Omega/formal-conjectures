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
Copyright 2026 Anthropic, PBC. From grh-lean, based on Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.Lib.Base

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The index of a product of subgroups is the product of the indices

One lemma of group theory, `New.Seesaw.index_pi_univ`: in a finite product of groups, the index of a
product of subgroups is the product of their indices (an infinite index is read as `0`).

## Relation to the literature

Known result: the index of a product of subgroups in a finite product of groups is the product of
the indices. Mathlib's `Subgroup.index_pi` is the case where all the factors are the same group.
-/

/-- In a finite product of groups `G i`, the index of the product `∏ i, H i` of subgroups
`H i ≤ G i` is the product of the indices of the `H i`. An infinite index is read as `0`. -/
lemma New.Seesaw.index_pi_univ {I : Type*} {G : I → Type*} [Fintype I] [∀ i : I, Group (G i)]
    (H : ∀ i : I, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i : I, (H i).index := by
  -- The cosets of a product subgroup are the tuples of cosets.
  have cosets : (∀ i : I, G i ⧸ H i) ≃ (∀ i : I, G i) ⧸ Subgroup.pi Set.univ H :=
    (Setoid.piQuotientEquiv fun i : I ↦ QuotientGroup.leftRel (H i)).trans
      (Quotient.congrRight fun x y ↦ by rw [QuotientGroup.leftRel_pi H])
  simp only [Subgroup.index_eq_card]
  rw [← Nat.card_congr cosets, Nat.card_pi]
