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

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Defs

/-!
# Row translation

Operations on signals and weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {R L X Y : Type} [CommRing R]

namespace Signal

/-- Translating the `Y` block of rows by signals independent of them. -/
def shiftVar (z : Y → Signal R L X) : X ⊕ Y → Signal R L (X ⊕ Y) :=
  Sum.elim (fun x => var (.inl x)) (fun y => var (.inr y) + rename Sum.inl (z y))

/-- Action of a row translation on polynomials. -/
def shift (z : Y → Signal R L X) :
    Signal R L (X ⊕ Y) →ₐ[R] Signal R L (X ⊕ Y) :=
  AlgHom.pi fun l =>
    (MvPolynomial.aeval (fun i => shiftVar z i l)).comp (Pi.evalAlgHom R _ l)

end Signal

/-- Apply a row translation to all taps of a system. -/
def Bose.shift (T : Bose R L (X ⊕ Y)) (z : Y → Signal R L X) :
    Bose R L (X ⊕ Y) :=
  { T with tap := fun i => Signal.shift z (T.tap i) }

/-- Apply a row translation to a series. We will only use this when
all the shifts have zero constant coefficient; formal substitution
then converges. -/
def BoseWeight.shift (z : Y → Signal R L X) (w : BoseWeight R L (X ⊕ Y)) :
    BoseWeight R L (X ⊕ Y) :=
  fun l => MvPowerSeries.subst
    (fun i => (↑(Signal.shiftVar z i l) : MvPowerSeries (X ⊕ Y) R)) (w l)

end OAI.NumberTheory.ExtendedRiemannHypothesis
