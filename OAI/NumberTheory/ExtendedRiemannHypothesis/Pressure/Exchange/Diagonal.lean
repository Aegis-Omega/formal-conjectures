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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Law
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Pure

/-!
# Lossless diagonal maps
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {L K X I Y J : Type} [Field K] [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} {p : PlanePrice v}

/-- If the factors in a diagonal map are invertible and the scores
exact, we have equality of pressures. -/
lemma Laws.diagonal_eq (h : Laws p)
    (a : Graded K L X I) (b : Graded K L Y J)
    (r : Deg Y J ≃+ Deg X I)
    (u : Deg X I → K)
    (hn : ∀ d, u d ≠ 0)
    (hu : a.degreeView.Pure u)
    (hr : b.degreeView = a.degreeView.comap r)
    (hl : b.label.center = a.label.center)
    (hc : ∀ l e, b.coeff l e = a.coeff l (r e) * u (r e))
    (hs : ∀ e, b.score e + Real.log (v (u (r e))) = a.score (r e)) :
    b.pressure p = a.pressure p := by
  apply le_antisymm
  · simpa using h.diagonal a b r u hu hr hl.le hc (η := 0) (by simp [hs])
  rw [← add_zero (b.pressure p), ← EReal.coe_zero]
  refine h.diagonal b a r.symm (fun e => (u (r e))⁻¹) ?_ ?_ hl.ge ?_ ?_
  · rw [hr]; exact (hu.comap r).hom invMonoidHom
  · ext; simp only [hr, View.rel_comap, AddEquiv.apply_symm_apply]
  · intro l d; simp [hc, hn]
  · intro d _; simpa using (hs (r.symm d)).ge

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
