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
import CvSWindowL138InterfaceV1
import CvSL138HBV1

/-!
# The 13/8 window (half-width 13/16) from the two remaining finite checks

`window_13_16_of_checks`: the Weil sign for every moment-zero test function of half-width `r` with `2r ≤ 13/8`,
given only `CentreIntervals` (membership of the centred lower form in the matrix-witness intervals) and
`checkAllowance = true`. Everything else (trace, τ and diagonal boxes bound to `boxes_l138.json`, the 719-row matrix
witness, the projector `lam`, `hfin`/`hlow` identities) is discharged. Conditional; not a closed window; not RH.
-/

namespace AEGIS.CvSWindowL138OfChecksV1

theorem window_13_16_of_checks (hC : AEGIS.CvSL138ChecksV1.CentreIntervals)
    (hA : AEGIS.CvSL138AllowanceEvalV1.checkAllowance = true)
    (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (hw : AEGIS.RHDyadicDiagonalV13.HalfWidthAt g r a) (h2r : 2 * r ≤ 13 / 8) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re :=
  AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_hB AEGIS.CvSL138ProjectorV1.lam
    (AEGIS.CvSL138HBV1.hB_of_checks hC hA) g hm r a hw h2r

end AEGIS.CvSWindowL138OfChecksV1

#print axioms AEGIS.CvSWindowL138OfChecksV1.window_13_16_of_checks
