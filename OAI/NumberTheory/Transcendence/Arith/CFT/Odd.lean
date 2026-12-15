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

public import OAI.NumberTheory.Transcendence.Arith.Arch
public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Arith.CFT.Char

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open NumberField Arith Local

namespace Arith.CFT.Char

variable {K : IntermediateField ℚ ℂ}

/-- Totally odd character of a totally real field. -/
def IsOdd [NumberField K] [IsTotallyReal K] (χ : GalChar K) : Prop :=
  ∀ g, χ (archConjK K g) = -1

/-- Nontrivial on the kernel of cyclotomy at p. -/
def Good (χ : GalChar K) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ g : GK K, cycQ p g = 1 ∧ χ g ≠ 1

end Arith.CFT.Char

end OAI.NumberTheory.Transcendence
