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
import CvSTraceSumL138C00V1
import CvSTraceSumL138C01V1
import CvSTraceSumL138C02V1
import CvSTraceSumL138C03V1
import CvSTraceSumL138C04V1
import CvSTraceSumL138C05V1
import CvSTraceSumL138C06V1
import CvSTraceSumL138C07V1
import CvSTraceSumL138C08V1
import CvSTraceSumL138C09V1
import CvSTraceSumL138C10V1
import CvSTraceSumL138C11V1
import CvSTraceSumL138C12V1
import CvSTraceSumL138C13V1
import CvSTraceSumL138C14V1
import CvSTraceSumL138C15V1
import CvSTraceSumL138C16V1
import CvSTraceSumL138C17V1
import CvSTraceSumL138C18V1
import CvSTraceSumL138C19V1

/-!
# `hT` data at 13/8: the low-band trace sum with Lean's `TD` is below `21/50`

`2 Σ (b − a) s TD` over the 1931 active cells of the low-band table (zero-slack cells contribute `0`), every cell checked
by `cellOk` (so `trialDist ≤ TD` on it by `CvSTraceCellL138V1.cell_sound`), summed from Lean's rational `TD` values
(`mkCell`, `K0`), not from the CSV. Not RH.
-/

namespace AEGIS.CvSTraceSumL138V1

open AEGIS.CvSTraceSumCoreL138V1

def Lall : List (ℕ × ℕ × ℕ) := AEGIS.CvSTraceSumL138C00V1.L ++ AEGIS.CvSTraceSumL138C01V1.L ++ AEGIS.CvSTraceSumL138C02V1.L ++ AEGIS.CvSTraceSumL138C03V1.L ++ AEGIS.CvSTraceSumL138C04V1.L ++ AEGIS.CvSTraceSumL138C05V1.L ++ AEGIS.CvSTraceSumL138C06V1.L ++ AEGIS.CvSTraceSumL138C07V1.L ++ AEGIS.CvSTraceSumL138C08V1.L ++ AEGIS.CvSTraceSumL138C09V1.L ++ AEGIS.CvSTraceSumL138C10V1.L ++ AEGIS.CvSTraceSumL138C11V1.L ++ AEGIS.CvSTraceSumL138C12V1.L ++ AEGIS.CvSTraceSumL138C13V1.L ++ AEGIS.CvSTraceSumL138C14V1.L ++ AEGIS.CvSTraceSumL138C15V1.L ++ AEGIS.CvSTraceSumL138C16V1.L ++ AEGIS.CvSTraceSumL138C17V1.L ++ AEGIS.CvSTraceSumL138C18V1.L ++ AEGIS.CvSTraceSumL138C19V1.L

theorem allOk_append (L M : List (ℕ × ℕ × ℕ)) : allOk (L ++ M) = (allOk L && allOk M) := by
  simp only [allOk, List.all_append]

theorem all_ok : allOk Lall = true := by
  unfold Lall
  simp only [allOk_append, AEGIS.CvSTraceSumL138C00V1.ok, AEGIS.CvSTraceSumL138C01V1.ok, AEGIS.CvSTraceSumL138C02V1.ok, AEGIS.CvSTraceSumL138C03V1.ok, AEGIS.CvSTraceSumL138C04V1.ok, AEGIS.CvSTraceSumL138C05V1.ok, AEGIS.CvSTraceSumL138C06V1.ok, AEGIS.CvSTraceSumL138C07V1.ok, AEGIS.CvSTraceSumL138C08V1.ok, AEGIS.CvSTraceSumL138C09V1.ok, AEGIS.CvSTraceSumL138C10V1.ok, AEGIS.CvSTraceSumL138C11V1.ok, AEGIS.CvSTraceSumL138C12V1.ok, AEGIS.CvSTraceSumL138C13V1.ok, AEGIS.CvSTraceSumL138C14V1.ok, AEGIS.CvSTraceSumL138C15V1.ok, AEGIS.CvSTraceSumL138C16V1.ok, AEGIS.CvSTraceSumL138C17V1.ok, AEGIS.CvSTraceSumL138C18V1.ok, AEGIS.CvSTraceSumL138C19V1.ok, Bool.and_self]

set_option maxHeartbeats 0 in
theorem sum_le : sumT Lall ≤ 21 / 50 := by
  unfold Lall
  simp only [sumT_append]
  have h : ((2798713850929407631051 / 10 ^ 24 : ℚ) + (1377094109301510437634 / 10 ^ 24 : ℚ) + (1974443610483463088099 / 10 ^ 24 : ℚ) + (2564838105930422932436 / 10 ^ 24 : ℚ) + (3114075468299288111483 / 10 ^ 24 : ℚ) + (3606211176322674905373 / 10 ^ 24 : ℚ) + (4037081775440536411120 / 10 ^ 24 : ℚ) + (4408247240179996444692 / 10 ^ 24 : ℚ) + (4723346677404753096527 / 10 ^ 24 : ℚ) + (5222500141678025007881 / 10 ^ 24 : ℚ) + (11251420037615686161063 / 10 ^ 24 : ℚ) + (16467351064261434629579 / 10 ^ 24 : ℚ) + (48517141356092343492133 / 10 ^ 24 : ℚ) + (243288769691107083510991 / 10 ^ 24 : ℚ) + (50335415752881792871477 / 10 ^ 24 : ℚ) + (10928861239045402758877 / 10 ^ 24 : ℚ) + (3207617214361088245519 / 10 ^ 24 : ℚ) + (1098114449010012805989 / 10 ^ 24 : ℚ) + (884618564235056594921 / 10 ^ 24 : ℚ) + (147604351786117838505 / 10 ^ 24 : ℚ)) ≤ 21 / 50 := by norm_num
  linarith [AEGIS.CvSTraceSumL138C00V1.sum_le, AEGIS.CvSTraceSumL138C01V1.sum_le, AEGIS.CvSTraceSumL138C02V1.sum_le, AEGIS.CvSTraceSumL138C03V1.sum_le, AEGIS.CvSTraceSumL138C04V1.sum_le, AEGIS.CvSTraceSumL138C05V1.sum_le, AEGIS.CvSTraceSumL138C06V1.sum_le, AEGIS.CvSTraceSumL138C07V1.sum_le, AEGIS.CvSTraceSumL138C08V1.sum_le, AEGIS.CvSTraceSumL138C09V1.sum_le, AEGIS.CvSTraceSumL138C10V1.sum_le, AEGIS.CvSTraceSumL138C11V1.sum_le, AEGIS.CvSTraceSumL138C12V1.sum_le, AEGIS.CvSTraceSumL138C13V1.sum_le, AEGIS.CvSTraceSumL138C14V1.sum_le, AEGIS.CvSTraceSumL138C15V1.sum_le, AEGIS.CvSTraceSumL138C16V1.sum_le, AEGIS.CvSTraceSumL138C17V1.sum_le, AEGIS.CvSTraceSumL138C18V1.sum_le, AEGIS.CvSTraceSumL138C19V1.sum_le]

end AEGIS.CvSTraceSumL138V1

#print axioms AEGIS.CvSTraceSumL138V1.all_ok
#print axioms AEGIS.CvSTraceSumL138V1.sum_le
