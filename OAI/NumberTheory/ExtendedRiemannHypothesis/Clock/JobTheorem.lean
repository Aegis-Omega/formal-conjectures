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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.JobSuccess
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Splitting

import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Integer.Realization
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Peel.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Tag.Job
import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Tree
import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Birth.Can

/-!
# Putting together a clock job

* Fan and timings by geometry.
* Correction formula by the ordered factorization, interpolation and efficiency arguments.
* Compute integrally. For this step we assume splitting is available.
* On the computation trace, derive both tag and peel guarantees.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

/-- The job theorem, assuming the fan split theorem. -/
public theorem jobThm (split : Fan.SplittingThm) : JobThm := by
  intro K _ _
  obtain ⟨b, h⟩ := realization split K
  refine ⟨b, ?_⟩
  intro p hb γ η pos le S j held small
  obtain ⟨n, fan, time, ends, card, span, ⟨_, peel⟩, speed⟩ := j.toPitch.exists_geometry
  obtain ⟨e, he⟩ := formulaThm p time card span
  obtain ⟨walls, hw, run⟩ := h p hb fan card he ends pos le S j.letter j.y small.2 small.1
  obtain ⟨speed⟩ := speed walls hw
  refine run.weaken fun T f r hr => ?_
  have held' := held.comap f f.map
  have tr := hr.2
  rw [← show (j.comap f).letter = (fun l => j.letter l ∘ f) from funext (j.comap_letter f)] at tr
  exact ⟨hr.1, (j.comap f).tag speed he held' tr,
    (j.comap f).peel (fun _ i _ h h' => fan.unique h (fan.inside_subset_cover i h'))
      peel hw he held' tr⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
