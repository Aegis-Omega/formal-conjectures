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
import CvSWindowL138OfChecksV1
import CvSL138CentreIntervalsV1
import CvSL138AllowanceModelsClosedV2

/-!
# The 13/8 window with both finite checks discharged

`window_13_16_of_checks` with `CentreIntervals` from the sharded kernel check
(`CvSL138CentreIntervalsV1`) and `checkAllowance = true` from CI run 47645691140.
Covers half-width `r` with `2r ≤ 13/8` only. Windows above 13/16 (`hLarge`) are open. Not RH.
-/

namespace AEGIS.CvSWindowL138ClosedV1

theorem window_13_16 (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (hw : AEGIS.RHDyadicDiagonalV13.HalfWidthAt g r a) (h2r : 2 * r ≤ 13 / 8) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re :=
  AEGIS.CvSWindowL138OfChecksV1.window_13_16_of_checks
    AEGIS.CvSL138CentreUpperV1.centreIntervals AEGIS.CvSL138ModelSumsV2.allowance_ok
    g hm r a hw h2r

end AEGIS.CvSWindowL138ClosedV1

#print axioms AEGIS.CvSWindowL138ClosedV1.window_13_16
