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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Signal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Weight
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data
public import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Local comparison

Pricings and phase weights in the local argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open OAI.NumberTheory.Transcendence.Tensor

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

/-- Pair of pricings to be compared at scale `t`.

We do not need homogeneity of the cold price. -/
structure Admissible (D : LocalData R K p) (t : ℝ) (P H : Pricing R K) : Prop where
  pos : 0 < t
  hot_map : P.map = D.φ
  cold_map : H.map = D.φ
  trivial : H.v = trivAV K
  hot : Real.log (P.v p) = -(D.c * Real.log p) / t
  bound {X : Type} [Finite X] (l : Layout Plane X) {x : X → K} (h : ∀ i, P.v (x i) ≤ 1) :
    P.price.val l x ≤ H.price.val l x

/-- Phase of a signal x with zero constant term. Weight e(S^n x),
with e(Z) = exp(π Z). -/
def phase [CharZero K] (D : LocalData R K p) (n : ℕ) (x : Signal R L X) :
    BoseWeight K L X :=
  fun l => PowerSeries.subst (↑(Signal.map D.φ x l) : MvPowerSeries X K) (D.exp n)

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
