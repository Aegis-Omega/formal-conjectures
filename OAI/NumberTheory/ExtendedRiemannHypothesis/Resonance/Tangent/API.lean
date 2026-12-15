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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.ProbeSpec
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Target

/-!
# Depth transfer (statement)

The depth model abstracts the radial-probe calculus, `Supports` the
availability of depth from cell holdings. `Seeded` is the output of
probe propagation (t:good). See `boostDep` for the explicit region
and profile, as in (t:boost).
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Probes (Depth)

/-- Whenever all main nodes have the seed depth as provided by
propagation, the difference between a pulse output and the scrambled
input reaches the boosted depth. -/
def DepthTransfer : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] {p : Params q} {E : Type} {V : View Plane E} {n : ℕ}
    {s : Setup p V n (ZMod q)} {D : Depth q E} {o : Sig n E (ZMod q)},
    Pulse s o → D.Supports V → s.Seeded D →
      ∀ j, D.Has (D.ι ((o - s.b) j)) p.boostDep

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
