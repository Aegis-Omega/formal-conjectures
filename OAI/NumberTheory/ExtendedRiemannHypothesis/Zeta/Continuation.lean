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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Symmetry
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Reflection
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory

/-!
# Dedekind zeta continuation and reflection of strip zeros

Assembly of the trivial-character case from Hecke L-function theory.
-/

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- For every number field, the entire pole-removed continuation
exists and its strip zeros are symmetric about the point `1/2`. -/
public theorem existsContinuation : ExistsContinuation := by
  let := Thesis.assemblyStepLTheory.{0}
  intro K _ _
  obtain ⟨g, hg⟩ := exists_of_trivialL K
  refine ⟨g, hg, ?_⟩
  intro s hs hs' hz
  have h0 : s ≠ 0 := by rintro rfl; simp at hs
  have h1 : s ≠ 1 := by rintro rfl; simp at hs'
  have h1' : 1 - s ≠ 1 := by simpa using h0
  rw [← meromorphicZeta_zero_iff h1, hg.meromorphicZeta_eq_L] at hz
  rw [← meromorphicZeta_zero_iff h1', hg.meromorphicZeta_eq_L]
  simpa only [inv_one] using hecke_reflect (1 : Hecke K) hs hs' hz

end OAI.NumberTheory.ExtendedRiemannHypothesis
