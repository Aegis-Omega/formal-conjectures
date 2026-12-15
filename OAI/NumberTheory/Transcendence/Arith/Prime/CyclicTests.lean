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

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs

/-! # Natural Chebotarev for cyclic tests on rational primes

Use tests on a finite Galois image invariant under conjugacy and
under replacing an element with another generator of its cyclic subgroup.
For this version, prime ideal theorems suffice; no need here for L-functions
of nontrivial characters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Prime.PIT

open Filter Topology Local

def CyclicChebotarev : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (q : GQ →* G)
    (_ : IsLocallyConstant q)
    (Q : GQ → Prop)
    (_ : ∀ σ τ, Q (τ * σ * τ⁻¹) ↔ Q σ)
    (_ : ∀ σ τ (m n : ℕ), q σ = q τ ^ m → q τ = q σ ^ n → (Q σ ↔ Q τ))
    (P : Nat.Primes → Prop),
    (∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : GQp p),
      IsGeoFrob g p.val → (P p ↔ Q (resQ ι g))) →
    Tendsto (fun n : ℕ =>
      ({p : Nat.Primes | p.val ≤ n ∧ P p}.ncard : ℝ) /
      {p : Nat.Primes | p.val ≤ n}.ncard)
      atTop (𝓝 ((q '' {σ | Q σ}).ncard / ((Set.range q).ncard : ℝ)))

end OAI.NumberTheory.Transcendence.Arith.Prime.PIT
