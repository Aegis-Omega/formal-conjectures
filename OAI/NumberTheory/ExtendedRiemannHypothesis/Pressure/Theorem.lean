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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

/-!
# The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Phase reduction along tag certificates. -/
public theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

/-- Asymptotic thermal-cold comparison via tag covers. -/
public theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
