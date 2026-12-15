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

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Finite.Prod

/-!
# Labels for finite reads

A label comprises the original label `base` and shares summing to its
signal. `ι` should be finite and nonempty when specifying a read.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Label with shares of a signal. -/
@[ext]
structure Shares (ι : Type) {E G : Type} [AddCommGroup G] (x : E → G) where
  base : E
  part : ι → G
  sum_part : ∑ᶠ i, part i = x base

namespace Shares
variable {ι E G : Type} [AddCommGroup G] {x : E → G}

instance [Finite ι] [Finite E] [Finite G] : Finite (Shares ι x) :=
  Finite.of_injective (fun z => (z.base, z.part))
    fun _ _ h => Shares.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma base_surjective [Nonempty ι] : Function.Surjective (base : Shares ι x → E) := by
  classical
  intro e
  inhabit ι
  refine ⟨⟨e, fun i => if i = default then x e else 0, ?_⟩, rfl⟩
  rw [finsum_eq_single _ default (fun _ h => ite_eq_right h), ite_eq_left rfl]

instance [Nonempty ι] [Nonempty E] : Nonempty (Shares ι x) :=
  (base_surjective (Classical.ofNonempty : E)).nonempty

end Shares
end OAI.NumberTheory.ExtendedRiemannHypothesis
