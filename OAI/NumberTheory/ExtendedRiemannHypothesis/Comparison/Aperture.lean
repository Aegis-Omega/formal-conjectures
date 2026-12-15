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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

/-!
# Aperture for reading digits

Definitions from "Precision and the read profile". Write the slopes
conditions without division.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

/-- Aperture Ω. -/
def aperture : Set Plane :=
  {P | 0 < P 0 ∧ 2 * P 0 ≤ P 1 ∧ P 1 ≤ 3 * P 0}

/-- Widened aperture Ω⁺. -/
def aperturePlus : Set Plane :=
  {P | 0 < P 0 ∧ 1.9 * P 0 ≤ P 1 ∧ P 1 ≤ 3.1 * P 0}

/-- Aperture mass Δ. -/
def apertureMass : ℝ := ∫ P in aperture, P 0 ∂angular

/-- Constraints (a:F) on an already nonnegative read profile. -/
structure ApertureProfile (F : Plane → ℝ) : Prop where
  le (P : Plane) : F P ≤ max (P 0) 0
  eqOn {P : Plane} : P ∈ aperture → F P = P 0
  outside {P : Plane} : P ∉ aperturePlus → F P = 0

end OAI.NumberTheory.ExtendedRiemannHypothesis
