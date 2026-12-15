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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Defs

/-!
# Normalized pressure over centered labels

For applications of the mask bounds to classical data (sensors, probes).
The input of each mask is a genuine signal on labels; all rows are those
introduced by the masks themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L α : Type} [CommRing R] [Field K] [Finite α]

/-- Bose system applying a family of masks to genuine signals.
The base classical data is `V` (always with implicit centering). -/
abbrev View.maskBose (V : View Plane L) (M : α → Mask) (x : α → L → R) :=
  (Bose.empty R V).masks M (fun i => Signal.C (x i))

/-- Pressure less dummy costs (including base). A real number when labels
are nonempty, scale positive, and all masks have profile negative at zero;
otherwise may use the dummy value `0` from `EReal.toReal`. -/
def Pricing.maskPrice [Finite L] (P : Pricing R K) (t : ℝ) (V : View Plane L)
    (M : α → Mask) (x : α → L → R) : ℝ :=
  ((Bose.empty R V).normPress P t M (fun i => Signal.C (x i))).toReal

end OAI.NumberTheory.ExtendedRiemannHypothesis
