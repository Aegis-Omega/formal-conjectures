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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Circuit
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Cone
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Cost

/-!
# Pulse saturation interface

At the completed pulse, suppose copying b to (-1,1) is still expensive in
the sense of `MirrorBudget` (cf. t:mirrorbudget). Then the joint finite-read
cost of the pulse output has the saturation lower bound needed for the digit
theorem, under explicit scale hypotheses.

This is the consequence of the manuscript saturation chapter needed here,
not the whole upper-cone saturation statement.
-/

@[expose] public section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

/-- Lower bound on the price of copying b. -/
def Setup.MirrorBudget {q n : ℕ} [Fact q.Prime] {p : Params q} {E : Type} [Finite E]
    {V : View Plane E} (s : Setup p V n (ZMod q)) (J : ColdPrice (ZMod q)) : Prop :=
  n * (Real.log q * coneIntegral - (p.B ^ 110)⁻¹) ≤
    J.center (V ⊔ View.copy !₂[-1, 1] (Function.swap s.b)) - J.center V

def PulseSaturation : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q}, 1000 * (q : ℝ) ^ 2 ≤ p.B →
  ∀ {τ : ℝ}, p.B⁻¹ ≤ τ → τ ≤ 1 →
  ∀ {n : ℕ} {E : Type} [Finite E] [Nonempty E] {V : View Plane E}
    {s : Setup p V n (ZMod q)} {o}, Pulse s o →
  ∀ {J}, s.MirrorBudget J →
  ∀ {F : Profile}, ApertureProfile F →
    n * (τ * apertureMass * Real.log q - p.B⁻¹) ≤
      J.readCost V (Function.swap o) (F.scale τ)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
