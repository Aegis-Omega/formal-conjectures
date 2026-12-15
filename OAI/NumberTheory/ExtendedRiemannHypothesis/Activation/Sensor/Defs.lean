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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Mask
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Defs

/-!
# Sensor systems and prices

A sensor has one input and the two-clause mask of a tent over the
horizontal coordinate. Here we equip a sensor family with labels and a
price, and pass to the barred limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
open Filter

/-- Fixed barred limit: an ultrafilter on `t` tending to infinity. -/
abbrev barFilter : Filter ℝ := (Ultrafilter.of atTop : Ultrafilter ℝ)

lemma barFilter_le : barFilter ≤ atTop := Ultrafilter.of_le _

lemma barFilter_pos : ∀ᶠ t in barFilter, 0 < t :=
  (eventually_gt_atTop 0).filter_mono barFilter_le

namespace Sensors
open OAI.NumberTheory.Transcendence.Tensor

variable {R L A : Type} (S : Sensors R L)

/-- Total dummy subtraction. -/
def dummy (t : ℝ) : ℝ := ∑ i, (S.masks i).dummy t

variable [CommRing R] (V : View Plane L)

/-- System applying the sensors to their inputs. -/
abbrev bose := V.maskBose S.masks S.z

variable [Finite L] [Field A] (P : Pricing R A)

/-- Normalized pressure: after dummy subtraction; still includes
the base price of the centered label tensor. -/
def price (t : ℝ) : ℝ := P.maskPrice t V S.masks S.z

/-- Barred normalized pressure (same convention). -/
def bar : ℝ := limUnder barFilter (S.price V P)

end Sensors
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
