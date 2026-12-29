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


import WeilWindowExhaustionV1

/-!
# First fall of the Weil windows

`W L` is `WindowArithmeticNonpositiveV1 L`. Windows are monotone (`windowArithmeticNonpositive_mono_v1`).
Order theory alone gives: either every window holds, or there is a first fall point `Ls ≥ L0` with all
windows below `Ls` good and all windows above `Ls` bad. A left-closedness hypothesis puts `Ls` itself
among the good windows. Nothing here proves a new window.
-/

namespace AEGIS.WindowFirstFallV1

open AEGIS.WeilWindowExhaustionV1

/-- Left-closedness of the window family at `Ls`: the open analytic step. -/
def LeftClosedAt (Ls : ℝ) : Prop :=
  (∀ L, L < Ls → WindowArithmeticNonpositiveV1 L) → WindowArithmeticNonpositiveV1 Ls

theorem first_fall {L0 : ℝ} (h0 : WindowArithmeticNonpositiveV1 L0) :
    (∀ L, WindowArithmeticNonpositiveV1 L) ∨
      ∃ Ls, L0 ≤ Ls ∧ (∀ L, L < Ls → WindowArithmeticNonpositiveV1 L) ∧
        (∀ L, Ls < L → ¬ WindowArithmeticNonpositiveV1 L) := by
  set G := {L : ℝ | WindowArithmeticNonpositiveV1 L}
  by_cases hb : BddAbove G
  · right
    have hne : G.Nonempty := ⟨L0, h0⟩
    refine ⟨sSup G, le_csSup hb h0, ?_, ?_⟩
    · intro L hL
      obtain ⟨L', hL', hlt⟩ := exists_lt_of_lt_csSup hne hL
      exact windowArithmeticNonpositive_mono_v1 hlt.le hL'
    · intro L hL hW
      exact absurd (le_csSup hb hW) (not_le.mpr hL)
  · left
    intro L
    rw [not_bddAbove_iff] at hb
    obtain ⟨L', hL', hlt⟩ := hb L
    exact windowArithmeticNonpositive_mono_v1 hlt.le hL'

/-- With left-closedness, the first fall point is itself a good window. -/
theorem first_fall_closed {L0 : ℝ} (h0 : WindowArithmeticNonpositiveV1 L0)
    (hc : ∀ Ls, LeftClosedAt Ls) :
    (∀ L, WindowArithmeticNonpositiveV1 L) ∨
      ∃ Ls, L0 ≤ Ls ∧ (∀ L, L ≤ Ls → WindowArithmeticNonpositiveV1 L) ∧
        (∀ L, Ls < L → ¬ WindowArithmeticNonpositiveV1 L) := by
  rcases first_fall h0 with h | ⟨Ls, h1, h2, h3⟩
  · exact Or.inl h
  · refine Or.inr ⟨Ls, h1, fun L hL => ?_, h3⟩
    rcases hL.lt_or_eq with hlt | rfl
    · exact h2 L hlt
    · exact hc L h2

/-- All windows hold iff no window above `L0` fails. -/
theorem all_windows_iff_no_fall {L0 : ℝ} (h0 : WindowArithmeticNonpositiveV1 L0) :
    (∀ L, WindowArithmeticNonpositiveV1 L) ↔
      ¬ ∃ Ls, L0 ≤ Ls ∧ (∀ L, L < Ls → WindowArithmeticNonpositiveV1 L) ∧
        (∀ L, Ls < L → ¬ WindowArithmeticNonpositiveV1 L) := by
  constructor
  · rintro hall ⟨Ls, -, -, h3⟩
    exact h3 (Ls + 1) (by linarith) (hall _)
  · intro hno
    rcases first_fall h0 with h | h
    · exact h
    · exact absurd h hno

end AEGIS.WindowFirstFallV1

#print axioms AEGIS.WindowFirstFallV1.first_fall
#print axioms AEGIS.WindowFirstFallV1.first_fall_closed
#print axioms AEGIS.WindowFirstFallV1.all_windows_iff_no_fall
