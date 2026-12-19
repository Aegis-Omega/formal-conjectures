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
import CvSTauL12V1
import CvSExpL138V1

open Finset

namespace AEGIS.CvSTauL138ConstantsV1

open AEGIS.CvSDigammaSeriesV1 AEGIS.CvSArchSourceV1 AEGIS.CvSArchLorentzV1
  AEGIS.CvSArctanTailV1 AEGIS.CvSTauSourceV1
open AEGIS.CvSTauL12V1 (piLo piHi pi_bounds j0 cw cw_cast rdn rup rdn_le le_rup atPartial
  atPartial_cast term_lo term_hi)

open AEGIS.CvSExpL138V1 (e1316Lo e1316Hi e1316_bounds)

/-! ## Rational enclosures of the constants -/

theorem exp_width (j : ℕ) :
    Real.exp (-archWidth j * (13 / 8)) = Real.exp (-13 / 16) ^ (4 * j + 1) := by
  rw [← Real.exp_nat_mul]; congr 1; unfold archWidth; push_cast; ring

def Ehi (j : ℕ) : ℚ := e1316Hi ^ (4 * min j j0 + 1)

def Elo (j : ℕ) : ℚ := if j < j0 then e1316Lo ^ (4 * j + 1) else 0

theorem E_bounds (j : ℕ) :
    (Elo j : ℝ) ≤ Real.exp (-archWidth j * (13 / 8)) ∧
      Real.exp (-archWidth j * (13 / 8)) ≤ Ehi j ∧ (Ehi j : ℝ) ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := e1316_bounds
  have hpos : 0 < Real.exp (-13 / 16) := Real.exp_pos _
  have hle1 : Real.exp (-13 / 16) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlo0 : (0 : ℝ) ≤ e1316Lo := by simp only [e1316Lo]; norm_num
  have hhi1 : (e1316Hi : ℝ) ≤ 1 := by simp only [e1316Hi]; norm_num
  rw [exp_width]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Elo]
    split_ifs
    · push_cast; exact pow_le_pow_left₀ hlo0 hlo _
    · push_cast; positivity
  · simp only [Ehi]; push_cast
    calc Real.exp (-13 / 16) ^ (4 * j + 1) ≤ Real.exp (-13 / 16) ^ (4 * min j j0 + 1) :=
          pow_le_pow_of_le_one hpos.le hle1 (by omega)
      _ ≤ (e1316Hi : ℝ) ^ (4 * min j j0 + 1) := pow_le_pow_left₀ hpos.le hhi _
  · simp only [Ehi]; push_cast
    exact pow_le_one₀ (by simp only [e1316Hi]; norm_num) hhi1

theorem Ehi_mono {j : ℕ} (hj : j0 ≤ j) :
    Real.exp (-archWidth j * (13 / 8)) ≤ Ehi j0 := by
  have h := (E_bounds j).2.1
  have : Ehi j = Ehi j0 := by simp only [Ehi]; rw [Nat.min_eq_right hj, Nat.min_self]
  rwa [this] at h


def omLo (k : ℕ) : ℚ := 16 * piLo * k / 13
def omHi (k : ℕ) : ℚ := 16 * piHi * k / 13

end AEGIS.CvSTauL138ConstantsV1

#print axioms AEGIS.CvSTauL138ConstantsV1.E_bounds
