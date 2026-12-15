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

public import OAI.NumberTheory.Transcendence.Arith.Place.RelativeLemmas

/-! # Transport finite places along isomorphisms -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- Identify finite places along an isomorphism (contravariantly). -/
def finPlaceEquiv (e : K ≃+* L) : FinPlace L ≃ FinPlace K where
  toFun := FinPlace.comap e.toRingHom
  invFun := FinPlace.comap e.symm.toRingHom
  left_inv v := Place.fin.inj (Place.comap_symm_eq e (w := .fin v) rfl)
  right_inv v := Place.fin.inj (Place.comap_symm_eq e.symm (w := .fin v) rfl)

theorem finPlaceEquiv_apply (e : K ≃+* L) (v : FinPlace L) :
    finPlaceEquiv e v = v.comap e.toRingHom := rfl

@[simp]
theorem finPlaceEquiv_symm (e : K ≃+* L) :
    (finPlaceEquiv e).symm = finPlaceEquiv e.symm := rfl

@[simp]
theorem absNorm_finPlaceEquiv (e : K ≃+* L) (v : FinPlace L) :
    (finPlaceEquiv e v).asIdeal.absNorm = v.asIdeal.absNorm := by
  conv_rhs => rw [FinPlace.absNorm_relF (show v.comap e.toRingHom = finPlaceEquiv e v from rfl)]
  rw [FinPlace.relF_equiv, pow_one]

end OAI.NumberTheory.ExtendedRiemannHypothesis
