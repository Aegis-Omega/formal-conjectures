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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Cover
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Reduction
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sample
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Gain

/-!
# Extraction interface
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
open NumberField OAI.NumberTheory.Transcendence.Tensor

/-- Recover low residues and exact outputs from sensors, in the sense of
a bound on the digit-characteristic price of the tensor with all the copies.

Uniformity: the large-`m` bound depends on field, log-width and site
constants and tolerance, not number of lanes, labels, lows, or the
auxiliary prime. Efficiency of the sensors is a separate matter.

Both primes are assumed to come with an appropriate residue price.
No Galois or splitting assumptions are used here. `z` can represent e.g.
the tuple of *already conjugated* outputs. -/
class Law : Prop where
  extract (K : Type) [Field K] [NumberField K]
    (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A)
        (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' →
      (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K)
        (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
