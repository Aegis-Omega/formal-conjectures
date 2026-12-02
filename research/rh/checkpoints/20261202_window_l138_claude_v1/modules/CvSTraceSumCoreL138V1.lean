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
import CvSTraceTDSoundProbeL138V1

/-! The trace sum `2 Σ (b − a) s TD` with Lean's own `TD` (`mkCell`, `K0`), and the cell check over a list. Not RH. -/

namespace AEGIS.CvSTraceSumCoreL138V1

open AEGIS.CvSTraceTDSoundProbeL138V1 AEGIS.CvSTraceCellL138V1

/-- Cells are stored as natural numerators: `[a/2²⁰, b/2²⁰]`, slack `s/10²⁰`. -/
def cA (x : ℕ × ℕ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ 20
def cB' (x : ℕ × ℕ × ℕ) : ℚ := (x.2.1 : ℚ) / 2 ^ 20
def cS (x : ℕ × ℕ × ℕ) : ℚ := (x.2.2 : ℚ) / 10 ^ 20

def allOk (L : List (ℕ × ℕ × ℕ)) : Bool := L.all fun x => cellOk (11 / 10) (mkCell (cA x) (cB' x))

def sumT (L : List (ℕ × ℕ × ℕ)) : ℚ :=
  L.foldr (fun x (acc : ℚ) => acc + 2 * (cB' x - cA x) * cS x * (mkCell (cA x) (cB' x)).TD K0) 0

theorem sumT_append (L M : List (ℕ × ℕ × ℕ)) : sumT (L ++ M) = sumT L + sumT M := by
  induction L with
  | nil => simp [sumT]
  | cons x L ih =>
    simp only [sumT, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih]; ring

end AEGIS.CvSTraceSumCoreL138V1
