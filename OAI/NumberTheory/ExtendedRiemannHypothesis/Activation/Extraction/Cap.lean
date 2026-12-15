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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Basic

/-!
# Capping a mask with another clause

This adds the third clause for the independent signal (catalyst).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Mask

variable (M : Mask) (a : Pair) (ha : M.profile 0 < a.b)

/-- Include the affine clause `a`. -/
def cap (ha : M.profile 0 < a.b) : Mask where
  Y := Option M.Y
  I := M.I
  J y := y.elim Empty M.J
  finiteJ
    | none => inferInstanceAs (Finite Empty)
    | some y => M.finiteJ y
  row y := y.elim a M.row
  head := M.head
  side
    | none => Empty.elim
    | some y => M.side y
  head_lt i
    | none => by
        have h : (M.head i).b ≤ M.profile 0 := by simpa using M.head_le i 0
        exact h.trans_lt ha
    | some y => M.head_lt i y
  side_lt
    | none => fun j => Empty.elim j
    | some y => M.side_lt y

theorem sideProfile_cap_none :
    (M.cap a ha).sideProfile none = a.pl := by
  refine le_antisymm ?_ ((M.cap a ha).row_le none)
  have : Finite ((M.cap a ha).J none) := inferInstanceAs (Finite Empty)
  apply finSup_le
  rintro (_ | j)
  · exact le_rfl
  · exact Empty.elim j

theorem profile_cap : (M.cap a ha).profile = M.profile ⊓ a.pl := by
  apply eq_of_forall_le_iff
  intro f
  simp only [profile, le_finInf_iff, Option.forall, clause_none, clause_some, le_inf_iff]
  change (f ≤ M.headProfile ∧ ∀ _y : Option M.Y, _) ↔ _
  rw [Option.forall, sideProfile_cap_none, @and_comm (f ≤ a.pl), ← and_assoc]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Mask
