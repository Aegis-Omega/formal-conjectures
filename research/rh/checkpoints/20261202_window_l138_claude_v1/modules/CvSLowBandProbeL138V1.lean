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
import CvSLowBandCellL138V1

/-!
# Probe: the cell `[3, 13/4]` needs no slack, with the boundary sum `B` of `hcert`

This is the cell where the sign convention of the low-band table was first wrong (with `d` instead of `d'` the
true need is about `0.42`). With the shared Lean-convention `d'` the kernel check passes at `s = 0`. Not RH.
-/

namespace AEGIS.CvSLowBandProbeL138V1

open AEGIS.CvSLowBandCellL138V1 AEGIS.CvSNoSlackCoreL138V1 AEGIS.RHKreinZetaBridgeV1 AEGIS.RHKreinZetaBridgeV3

set_option maxRecDepth 100000 in
theorem cell_3_13_4 : lowOk 3 (13 / 4) 0 = true := by decide +kernel

theorem no_slack_3_13_4 {t : ℝ} (h1 : 3 ≤ |t|) (h2 : |t| ≤ 13 / 4) :
    0 ≤ Wt t * (ScertM 5 t - 11 / 10) + B t := by
  have := low_sound cell_3_13_4 (t := t) (by push_cast; linarith) (by push_cast; linarith)
  simpa using this

end AEGIS.CvSLowBandProbeL138V1

#print axioms AEGIS.CvSLowBandProbeL138V1.cell_3_13_4
#print axioms AEGIS.CvSLowBandProbeL138V1.no_slack_3_13_4
