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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.PriceLaws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Patch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.CopyLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Space
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Placement
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Comparison
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Normalization

/-!
# Spectral-space inputs

The class `SpectralPrice` collects the spectral comparison and geometry laws.

Tensor rates use binary logarithms. Plane prices use natural logarithms.
We set the rate of the zero tensor to zero, so comparisons of logarithmic
values concern nonzero tensors unless specified otherwise.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/-- Shared parameters. The class fields can be used as instances via
`open scoped SpectralPrice` when given an instance of `SpectralPrice`. -/
class SpectralPrice : Prop where
  canon : PriceCorrespondence
  world : PriceHull
  placements : Placements
  flat : FlatLaw
  copy : CopyLaw
  joint : JointConvexity
  triangle : TriangleWidthLaw
  cloning : LabelCopyBound
  widthScale : WidthScale
  spectral : Spectral

namespace SpectralPrice

attribute [scoped instance] canon world placements cloning widthScale spectral

end SpectralPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
