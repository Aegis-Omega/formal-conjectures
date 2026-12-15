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

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

/-!
# Logarithmic price bounds

For upper bounds, the log price of the zero tensor is treated as minus infinity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy

open OAI.NumberTheory.Transcendence

open Tensor Schanuel.TensorPrice
open scoped Classical

/-! ## Testing log-price bounds -/

section
variable {K E X : Type} [Field K]

/-- Tensor as priced object. -/
abbrev lot [Finite X] (L : Layout E X) (x : X → K) : Obj K E := (Raw.of L x).obj

/-- Log price ≤ c. -/
def Fits (p : Price K E) (x : Obj K E) (c : ℝ) : Prop := x ≠ 0 → p x ≤ c

/-- Binary-selector width. -/
abbrev wid (p : Price K E) (s : Finset E) : ℝ := p.width ((↑) : s → E)

end

/-- One coordinate leg per index, placed at the given site. -/
abbrev legs {I S : Type} (D : I → Type) (a : I → S) :=
  Layout.pi fun i => Layout.atom (a i) (D i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy
