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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Batch
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Radial

/-!
# Probe cost bounds involve convergent integrals

Probe profiles are bounded and vanish near zero, so integrable even
against the limiting measure `radial`.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

theorem IsProbe.integrable {f : PL} (hf : IsProbe f) : Integrable f radial := by
  obtain ⟨c, hc⟩ := hf.bounded
  refine (integrableOn_iff_integrable_of_support_subset Set.Subset.rfl).mp ?_
  refine .of_bound (radial_lt_top ?_) f.continuous.aestronglyMeasurable c
    (.of_forall fun P ↦ ?_)
  · exact hf.vanishes.mono fun _ h ↦ not_not.mpr h
  · simpa only [Real.norm_of_nonneg (hf.nonneg P)] using hc P

theorem IsProbe.integrable_deficit {f : PL} (hf : IsProbe f) {g : Plane → ℝ}
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P) :
    Integrable (fun P ↦ max (f P - g P) 0) radial :=
  hf.integrable.mono_nonneg
    ((f.continuous.measurable.sub hg).max measurable_const).aestronglyMeasurable
    (.of_forall fun _ ↦ le_max_right _ _)
    (.of_forall fun P ↦ max_le (sub_le_self _ (hg0 P)) (hf.nonneg P))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes
