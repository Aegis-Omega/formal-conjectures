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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Strip zero reflection symmetry (consequence of the functional equation). -/
def ReflectsZeros (g : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → g (1 - s) = 0

/-- Continuation and reflection input for the critical-line theorem. -/
def ExistsContinuation : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ g, IsContinuation K g ∧ ReflectsZeros g

end OAI.NumberTheory.ExtendedRiemannHypothesis
