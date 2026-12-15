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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Low.Local
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.ProductFormula
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Pricing

/-!
# Evaluating pressures with the arithmetic prices

At global and local integral coefficients. The evaluation field is a common
extension of the number field (eventually, an algebraic closure), holding
all the roots needed in tag comparisons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
open NumberField OAI.NumberTheory.Transcendence.Arith

variable {A K : Type} [Field A] [Field K] [NumberField K]

/-- Cold evaluation on global integers. -/
def global (H : ColdPrice A) (i : K →+* A) : Pricing (𝓞 K) A :=
  H.pricing.comp (i.comp (algebraMap (𝓞 K) K))

variable {H : ColdPrice A} {i : K →+* A} {t : ℝ} {v : FinPlace K}

/-- Sample evaluation on local integers. -/
def Sample.atWhole (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing v.whole A where
  v := p.av
  price := p.price
  map := i.comp v.whole.subtype
  integral x := by
    rw [RingHom.comp_apply, p.av_map]
    exact Real.rpow_le_one (v.abv.nonneg _) (v.abv_whole_le_one x) ht

/-- Sample evaluation on global integers. -/
def Sample.pricing (p : H.Sample i t v) (ht : 0 ≤ t) : Pricing (𝓞 K) A :=
  (p.atWhole ht).comp v.toWhole

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
