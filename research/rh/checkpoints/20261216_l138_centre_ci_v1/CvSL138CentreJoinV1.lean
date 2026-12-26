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

import CvSL138CentreUpperBaseV1
import CvSL138ChecksV1
import CvSL138AllowanceModelsClosedV2

/-! From the upper-triangle check to `CentreIntervals` and the compressed gap. -/

namespace AEGIS.CvSL138CentreUpperV1

open Finset
open AEGIS.CvSL138CentreFastV1 AEGIS.CvSL138AllowanceRangeV1 AEGIS.CvSL138ChecksV1
open AEGIS.CvSL138CentredMatrixV1 AEGIS.CvSL138GramFormV1 AEGIS.CvSL138CentredTransferV1
open AEGIS.CvSL138BoxDataV1

theorem centreIntervals_of_upper (h : checkRange (upperRow E) 0 719 = true) :
    CentreIntervals := by
  intro i j
  exact centre_of_upper E (upper_of_range h) i j

/-- The compressed L138 gap is nonnegative for every E and τ in the boxes. -/
theorem compressedGap_nonneg_of_upper (h : checkRange (upperRow E) 0 719 = true)
    (E' : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E' m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - midpoint (tauBox n)| ≤ radius (tauBox n))
    (z : Fin 719 → ℂ) : 0 ≤ form (compressedGap E' τ) z :=
  compressedGap_nonneg_of_checks (centreIntervals_of_upper h)
    AEGIS.CvSL138ModelSumsV2.allowance_ok E' τ hE hτ z

end AEGIS.CvSL138CentreUpperV1

#print axioms AEGIS.CvSL138CentreUpperV1.centreIntervals_of_upper
#print axioms AEGIS.CvSL138CentreUpperV1.compressedGap_nonneg_of_upper
