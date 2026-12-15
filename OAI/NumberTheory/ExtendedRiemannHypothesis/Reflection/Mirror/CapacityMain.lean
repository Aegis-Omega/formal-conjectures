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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacitySpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.FitAddPoint
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.WidthLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityExchange
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.CapacityContraction

@[expose] public section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable [WidthLaw] [PriceHull]

lemma bound {K : Type} [Field K] {S : Finset Plane} (hS : Controls S)
    {p : Price K Plane} (hd : p.d = dist)
    (q : Price K (Option Plane)) (hq : q.pull some = p)
    (hw : wid q (insert none (S.image some)) ≤ wid p S) :
    1 ≤ q.d none (some tip) := by
  classical
  obtain ⟨X, _, _, _, r, g, hrd, hg⟩ := PriceHull.hull q
  have isom : Isometry (g ∘ some) := by
    refine Isometry.of_dist_eq (fun x y => ?_)
    dsimp only [Function.comp_apply]
    rw [← hrd, ← Price.d_pull, hg, ← Price.d_pull, hq, hd]
  rw [← hg, Price.d_pull, hrd]
  apply separation hrd hS isom
  rw [← Finset.image_image, ← Finset.image_insert, WidthLaw.image, WidthLaw.image, hg]
  exact hw.trans (by rw [WidthLaw.image, hq])

/-- Lower bound of ERH `t:capacity`. -/
theorem controlledVectors (add : AddPoint) : ControlledVectors := by
  intro K _ hn S hS p hd ε hε N
  by_contra contra
  obtain ⟨q, hq, hw, ht⟩ := add hn hS p hd (1 - ε)
    (fun x y hx _ a b res => not_lt.mp fun gap => contra (of_inconsistent hx res gap N))
  exact (sub_lt_self (1 : ℝ) hε).not_ge ((bound hS hd q hq hw).trans ht)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity
