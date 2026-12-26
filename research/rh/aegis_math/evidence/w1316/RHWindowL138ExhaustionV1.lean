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

import RHDyadicDiagonalV13
import WeilWindowExhaustionV1
import V13Scratch

/-!
# The window `2r ≤ 13/8` in the window-exhaustion chain

Same argument as `RHWindowL118ExhaustionV1`, with the 13/8 window in place of 11/8.
`Window1316` is exactly the statement of `AEGIS.CvSWindowL138ClosedV1.window_13_16`
(formal-conjectures `470ebf56`, CI run 49997652890). It is a hypothesis here because that
module's import closure is not available in this environment. Not RH.
-/

set_option autoImplicit false
noncomputable section

namespace AEGIS.RHWindowL138ExhaustionV1

open AEGIS.RHDyadicDiagonalV13
open AEGIS.WeilThreeBlockTranslatedPacketsV22
open AEGIS.WeilWindowExhaustionV1
open AEGIS.WeilAutocorrelationExplicitFormulaV10
open AEGIS.RHFinalClosureV1
open AEGIS.V13Scratch

/-- The statement of `AEGIS.CvSWindowL138ClosedV1.window_13_16`. -/
def Window1316 : Prop :=
  ∀ (g : WeilCompactSmoothGV1) (_hm : WeilMomentConditionsV1 g) (r a : ℝ)
    (_hw : HalfWidthAt g r a) (_h2r : 2 * r ≤ 13 / 8),
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re

/-- Every log window `[−L, L]` with `L ≤ 13/16` has the arithmetic sign. -/
theorem window_le_thirteen_sixteenths (hW : Window1316) {L : ℝ} (hL : L ≤ 13 / 16) :
    WindowArithmeticNonpositiveV1 L := by
  intro g hm hwindow
  have hw : HalfWidthAt g L 0 := by
    simpa [HalfWidthAt, LogSupportIn, LogWindowContainsV1] using hwindow
  exact (autocorrelation_arithmetic_nonpositive_iff_zero_nonnegative_v10 g hm).mpr
    (hW g hm L 0 hw (by linarith))

/-- The final sign residual is equivalent to the sign on the windows `L > 13/16`. -/
theorem final_sign_iff_windows_above_thirteen_sixteenths (hW : Window1316) :
    FinalSignResidualV1 ↔ ∀ L : ℝ, 13 / 16 < L → WindowArithmeticNonpositiveV1 L := by
  have e : FinalSignResidualV1 ↔ UniversalArithmeticNonpositiveV1 := Iff.rfl
  rw [e, universal_arithmetic_nonpositive_iff_all_windows_v1]
  constructor
  · intro h L hL
    exact h L (by linarith)
  · intro h L _
    rcases le_or_gt L (13 / 16) with hle | hlt
    · exact window_le_thirteen_sixteenths hW hle
    · exact h L hlt

/-- RH is equivalent to the sign on the windows `L > 13/16`, given the 13/8 window. -/
theorem rh_iff_windows_above_thirteen_sixteenths (hW : Window1316) :
    RiemannHypothesis ↔ ∀ L : ℝ, 13 / 16 < L → WindowArithmeticNonpositiveV1 L :=
  final_sign_iff_rh_v13.symm.trans (final_sign_iff_windows_above_thirteen_sixteenths hW)

end AEGIS.RHWindowL138ExhaustionV1

#print axioms AEGIS.RHWindowL138ExhaustionV1.window_le_thirteen_sixteenths
#print axioms AEGIS.RHWindowL138ExhaustionV1.final_sign_iff_windows_above_thirteen_sixteenths
#print axioms AEGIS.RHWindowL138ExhaustionV1.rh_iff_windows_above_thirteen_sixteenths
