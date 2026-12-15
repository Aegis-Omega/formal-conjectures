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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Contract
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

@[expose] public section

/-!
# Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/-- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
