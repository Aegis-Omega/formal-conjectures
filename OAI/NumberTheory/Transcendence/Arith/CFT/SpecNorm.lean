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

public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm

/-! Interface for the cyclic lower norm bound. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith.CFT

structure NormBoundAt (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] : Prop where
  isOpen : IsOpen ((Idele.normMap (algebraMap K L)).range : Set (Idele K))
  mem (x : Idele K) :
    x ∈ (Idele.normMap (algebraMap K L)).range ↔
    ∀ (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v),
      x v ∈ (Place.normMap h).range
  index [IsCyclic Gal(L/K)] :
    let k := ((Idele.diag (K := K)).range ⊔
      (Idele.normMap (algebraMap K L)).range).index
    k ≠ 0 ∧ Module.finrank K L ∣ k
  localIndex (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v)
      [IsCyclic (MulAction.stabilizer Gal(L/K) w)] :
    (Place.normMap h).range.index = w.relDeg (algebraMap K L)

def NormBound : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L], NormBoundAt K L

end OAI.NumberTheory.Transcendence.Arith.CFT
