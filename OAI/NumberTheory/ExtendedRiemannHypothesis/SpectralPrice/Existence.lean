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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.SpectralPrice.Laws
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Convexity
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.Cost
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Entropy
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.FlatLaw
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Triangle
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.StrictComparison

@[expose] public section

/-!
# Unconditional spectral-space inputs

The tensor rate estimates imply all the spectral comparison laws.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

attribute [local instance] priceHull labelCopyBound

theorem spectralPrice : SpectralPrice where
  canon := priceCorrespondence
  world := priceHull
  placements := placementRules
  flat := flatLaw_of_jointConvexity jointConvexity triangleWidthLaw
  copy := entropyCopyLaw
  joint := jointConvexity
  triangle := triangleWidthLaw
  cloning := labelCopyBound
  widthScale := widthScale
  spectral := spectralComparison

end OAI.NumberTheory.ExtendedRiemannHypothesis
