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

import CvSL138CentreRangeV1
import CvSL138MatrixWitnessV1

/-! The packed L138 witness as the target of the centre checks. -/

namespace AEGIS.CvSL138CentreUpperV1

open AEGIS.CvSL138IntegerCheckV1 AEGIS.CvSL138AllowanceRangeV1

/-- The witness entry used by `CentreIntervals`. -/
def E (i j : Fin 719) : Entry := (witness i).entries.getD j.val ⟨0, 0⟩

theorem single {f : ℕ → Bool} {i : ℕ} (h : f i = true) : checkRange f i 1 = true := by
  simp [checkRange, h]

end AEGIS.CvSL138CentreUpperV1
