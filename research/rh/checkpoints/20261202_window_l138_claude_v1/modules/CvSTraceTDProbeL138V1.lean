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
import CvSTraceTDL138V1

/-!
# Probe: `TD` on the active low-band cell `[536, 538]` with clipped trigonometric enclosures

The CSV of the low-band trace check gives `TD ≤ 110473307871858099 / 10²⁰` on this cell (the cell where clipping changes
the unclipped mirror most, `2.73·10⁻³ → 1.10·10⁻³`). The kernel re-checks the constants, the cell conditions and the
bound. Rational arithmetic only (see `CvSTraceTDL138V1`). Not RH.
-/

namespace AEGIS.CvSTraceTDProbeL138V1

open AEGIS.CvSTraceTDL138V1

theorem const_ok : constOk K0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem cell_ok : tdOk (mkCell 536 538) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Lean's own `TD` agrees with the CSV value to `10⁻⁹` relative (the two implementations round differently;
the Lean trace sum uses this Lean value, never the CSV number). -/
theorem td_le_csv : (mkCell 536 538).TD K0 ≤ 110473307871858099 / 10 ^ 20 * (1 + 1 / 10 ^ 9) := by decide +kernel

set_option maxRecDepth 100000 in
theorem csv_le_td : (110473307871858099 / 10 ^ 20 : ℚ) ≤ (mkCell 536 538).TD K0 := by decide +kernel

end AEGIS.CvSTraceTDProbeL138V1

#eval (toString ((AEGIS.CvSTraceTDL138V1.mkCell 536 538).TD AEGIS.CvSTraceTDL138V1.K0 : ℚ).toFloat)
#print axioms AEGIS.CvSTraceTDProbeL138V1.cell_ok
#print axioms AEGIS.CvSTraceTDProbeL138V1.td_le_csv
#print axioms AEGIS.CvSTraceTDProbeL138V1.const_ok
