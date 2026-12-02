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
import Mathlib

/-!
# The 13/8 trace gap: `T ≤ 21/50` gives `κ ≥ 63`

With `m = 11/10`, `LT = 13/8` and any trace bound `T ≤ 21/50`: `0 < m − T/(2π)` and
`63 ≤ (2π)²·LT·(m − T/(2π))` (about `66.279` at `T = 21/50`). This is the factor comparison used by `hlow`; the
multiplication by the low form needs its nonnegativity, which belongs to the row side. Not RH.
-/

namespace AEGIS.CvSTraceKappaL138V1

theorem gap_pos {T : ℝ} (hT : T ≤ 21 / 50) : 0 < 11 / 10 - T / (2 * Real.pi) := by
  have hpi := Real.pi_gt_three
  have h2 : T / (2 * Real.pi) ≤ (21 / 50) / (2 * Real.pi) := by gcongr
  have h3 : (21 / 50 : ℝ) / (2 * Real.pi) ≤ 21 / 300 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

theorem kappa_ge_63 {T : ℝ} (hT : T ≤ 21 / 50) :
    (63 : ℝ) ≤ (2 * Real.pi) ^ 2 * (13 / 8) * (11 / 10 - T / (2 * Real.pi)) := by
  have hpi := Real.pi_gt_d2
  have hpi0 := Real.pi_pos
  have e : (2 * Real.pi) ^ 2 * (13 / 8) * (11 / 10 - T / (2 * Real.pi)) =
      143 / 20 * Real.pi ^ 2 - 13 / 4 * T * Real.pi := by field_simp; ring
  rw [e]
  have hT' : 13 / 4 * T * Real.pi ≤ 13 / 4 * (21 / 50) * Real.pi := by
    have := mul_le_mul_of_nonneg_right hT hpi0.le; nlinarith
  nlinarith

end AEGIS.CvSTraceKappaL138V1

#print axioms AEGIS.CvSTraceKappaL138V1.gap_pos
#print axioms AEGIS.CvSTraceKappaL138V1.kappa_ge_63
