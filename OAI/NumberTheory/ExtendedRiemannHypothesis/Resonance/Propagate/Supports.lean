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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.SeedDepth
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Tariff

/-!
# Depth support from holdings
-/

public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace
variable {q : ℕ} {E : Type} {V : View Plane E}

/-- Holdings over a cell supply depth given by its support function,
after any probe stack. -/
theorem Tariff.supports (D : Tariff q V) (X : Batch q E) :
    (D.depth X).Supports V := by
  intro K x hx
  refine Depth.cover_finset (s := K.vertices) (g := fun a P ↦ ⟪a, P⟫)
    (fun _ ha ↦ D.holds X (hx _ (K.vertices_subset ha))) ?_
  intro P _
  rw [K.support_eq]
  obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' K.vertices_nonempty (fun z ↦ ⟪z, P⟫)
  exact ⟨a, ha, he.le⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
