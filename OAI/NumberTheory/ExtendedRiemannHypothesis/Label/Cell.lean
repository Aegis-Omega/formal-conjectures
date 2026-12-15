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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Holds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Base

/-!
# Holding a signal on a polytope

The convexity lemma in `Holds` means we can reason with the
`Cell` operations ignoring the particular choice of generating
set or the particular copies introduced.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace View

variable {E X : Type} {V : View Plane E} {x : E → X}

lemma holdsOn_hull_iff {s : Finset Plane} :
    V.center.HoldsOn (Cell.hull s) x ↔ V.center.HoldsOn s x :=
  ⟨fun h => h.subset (fun _ => Cell.mem_hull), fun h => h.insert_zero.convexHull⟩

lemma holdsOn_vertices_iff {K : Cell} :
    V.HoldsOn K.vertices x ↔ V.HoldsOn K x := by
  refine ⟨fun h => ?_, fun h => h.subset K.vertices_subset⟩
  simpa only [K.convexHull_vertices] using h.convexHull

lemma holdsOn_seg_iff {s : Plane} :
    V.center.HoldsOn (Cell.seg s) x ↔ V.center.Holds s x := by
  rw [Cell.seg, holdsOn_hull_iff]
  simp [HoldsOn]

lemma holdsOn_sup_iff {K L : Cell} :
    V.HoldsOn (↑(K ⊔ L : Cell)) x ↔ V.HoldsOn K x ∧ V.HoldsOn L x :=
  ⟨fun h => ⟨h.subset (show K ≤ _ from le_sup_left), h.subset (show L ≤ _ from le_sup_right)⟩,
   fun h => (h.1.union h.2).convexHull⟩

lemma holdsOn_zero (V : View Plane E) (x : E → X) : V.center.HoldsOn (0 : Cell) x := by
  rintro s (h : s = 0)
  subst s
  exact V.holds_zero _

lemma holdsOn_of_copies {s : Finset Plane} (h : copies s x ≤ V.center) :
    V.center.HoldsOn (Cell.hull s) x :=
  holdsOn_hull_iff.mpr (fun _ hs => .actual (fun _ _ ht => h ht hs))

lemma holdsOn_copies (s : Finset Plane) (x : E → X) :
    (copies s x).center.HoldsOn (Cell.hull s) x :=
  holdsOn_of_copies le_sup_left

end View
end OAI.NumberTheory.ExtendedRiemannHypothesis
