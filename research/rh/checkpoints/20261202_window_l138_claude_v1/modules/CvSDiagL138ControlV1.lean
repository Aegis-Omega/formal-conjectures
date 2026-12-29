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
import CvSDiagL138D0V1

/-! The control diagonal box of the v2 Gram package, `n = 1`, in the form of `OpenHfin1500GramV2`. Not RH. -/

namespace AEGIS.CvSDiagL138ControlV1

open AEGIS.CvSDiagL138DataV1 AEGIS.CvSDiagL138CoreV1 AEGIS.CvSLowBlockMatrixV1

theorem dLo_one : dLo 1 = (62751943323787 : ℚ) / 2 ^ 48 := by
  decide +kernel

theorem dHi_one : dHi 1 = (62751943323805 : ℚ) / 2 ^ 48 := by
  decide +kernel

/-- **Control box**: the first uncovered diagonal of the v2 package. -/
theorem control_n1 :
    (((62751943323787 : ℚ) / 2 ^ 48 : ℚ) : ℝ) ≤ cvsEntry 5 (13 / 8) 1 1 ∧
    cvsEntry 5 (13 / 8) 1 1 ≤ (((62751943323805 : ℚ) / 2 ^ 48 : ℚ) : ℝ) := by
  have h := diagCheck_sound (M := 5) le_rfl (mem_of_chk AEGIS.CvSDiagL138D0V1.c1 le_rfl (by norm_num))
  rw [dLo_one, dHi_one] at h
  exact_mod_cast h

end AEGIS.CvSDiagL138ControlV1

#print axioms AEGIS.CvSDiagL138ControlV1.control_n1
