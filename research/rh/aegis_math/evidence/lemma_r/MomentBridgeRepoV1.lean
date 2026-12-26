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

import MomentBridgeV1
import WeilLogCoordinateIsometryV21
import WeilCriterionCompactSmoothV1

/-!
# Lemma R, bridge for R4 on the repository types

`MomentBridgeV1` restates the body of `logLift` so that it needs Mathlib only. This module checks
that the restatement is the repository definition (`logLift_eq`, by `rfl`) and states the bridge for
`WeilMomentConditionsV1` on `WeilCompactSmoothGV1` itself: the two Weil moments of `g` vanish iff
`mom (-1/2)` and `mom (1/2)` of `AEGIS.WeilLogCoordinateIsometryV21.logLift g` vanish.
-/

namespace AEGIS.MomentBridgeRepoV1

open AEGIS.MomentKillV1

theorem logLift_eq (g : ℝ → ℂ) :
    AEGIS.WeilLogCoordinateIsometryV21.logLift g = AEGIS.MomentBridgeV1.logLift g := rfl

theorem weilMomentConditions_iff_mom (g : WeilCompactSmoothGV1) :
    WeilMomentConditionsV1 g ↔
      (mom (-(1 / 2)) (AEGIS.WeilLogCoordinateIsometryV21.logLift g.1) = 0 ∧
        mom (1 / 2) (AEGIS.WeilLogCoordinateIsometryV21.logLift g.1) = 0) :=
  AEGIS.MomentBridgeV1.weilMoments_iff_mom g.1

end AEGIS.MomentBridgeRepoV1

#print axioms AEGIS.MomentBridgeRepoV1.logLift_eq
#print axioms AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom
