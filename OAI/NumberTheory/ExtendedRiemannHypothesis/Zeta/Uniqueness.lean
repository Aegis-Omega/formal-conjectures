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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Symmetry
public import Mathlib.Analysis.Meromorphic.NormalForm
import OAI.NumberTheory.Transcendence.Arith.Thesis.Mero

/-!
# Meaning and uniqueness of the continuation

For `hg : IsContinuation K g`, we prove `g` is uniquely determined and that
`meromorphicZeta g` is the meromorphic continuation of the ideal-counting series, with
a simple pole at 1 and no other poles. Its zeros are precisely the zeros of `g`.
-/

public section

open Filter Topology NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

namespace IsContinuation

variable {K : Type} [Field K] [NumberField K] {f g : ℂ → ℂ} {s : ℂ}
variable (hg : IsContinuation K g)
include hg

/-- Any meromorphic function agreeing on the right half-plane has the same
punctured germs as this continuation everywhere, hence also the same orders. -/
theorem meromorphic_unique (hf : MeromorphicOn f Set.univ)
    (hf' : ∀ z : ℂ, 1 < z.re → f z = dedekindZeta K z) (s : ℂ) :
    meromorphicZeta g =ᶠ[𝓝[≠] s] f := by
  apply OAI.NumberTheory.Transcendence.Arith.Thesis.mero_eq hg.meromorphicOn hf (x := 2)
  refine EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds
  filter_upwards [eventually_one_lt_re] with z hz
  rw [hg.meromorphicZeta_eq hz, hf' z hz]

end IsContinuation
end OAI.NumberTheory.ExtendedRiemannHypothesis
