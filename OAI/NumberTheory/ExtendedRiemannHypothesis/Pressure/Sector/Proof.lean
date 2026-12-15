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

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Product
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Presentation
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Diagonal
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Comparison
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Kernel
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Placement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Wire

/-!
# Proof of the sector calculus
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

private theorem laws {K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v) :
    Laws p where
  prod := pressure_prod p
  finite := fun a h => pressure_finite p a h
  reindex := pressure_reindex p
  label := pressure_label p
  face := pressure_face p
  diagonal := pressure_diagonal p
  kernel := by
    intro L X I Y J _ _ _ _ _ a b R _ φ hv U hl hp hfin hcoeff η hscore
    exact pressure_kernel p a b φ hv U hl hp hfin hcoeff hscore
  kernel_copy := by
    intro L X I L' Y J _ _ _ _ _ _ a b R _ φ hv f B hf Q s g hl U hp hfin hcoeff η hscore
    exact Transform.pressure ⟨φ, hv, f, B, hf, s, g, hl, U, hp, hfin, hcoeff, hscore⟩ p
  convex := pressure_convex p
  translate := pressure_translate p
  wire := fun a x i h => pressure_wire p a x i h

public theorem law : Law := ⟨laws⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
