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


import CvSWindowL138ClosedV1
import RHWindowL138ExhaustionV1

/-!
Junction of the kernel-checked `window_13_16` (release
`l138-close-run-49997652890-final`) with the conditional exhaustion
`rh_iff_windows_above_thirteen_sixteenths`. Result: RH is equivalent to the
window condition for every `L > 13/16`; every window `L ≤ 13/16` holds.
-/

namespace AEGIS.Junction1316V1

open AEGIS.RHWindowL138ExhaustionV1

theorem window1316 : Window1316 := AEGIS.CvSWindowL138ClosedV1.window_13_16

theorem window_le_13_16 {L : ℝ} (hL : L ≤ 13 / 16) :
    AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L :=
  window_le_thirteen_sixteenths window1316 hL

theorem rh_iff_windows_above_13_16 :
    RiemannHypothesis ↔ ∀ L : ℝ, 13 / 16 < L →
      AEGIS.WeilWindowExhaustionV1.WindowArithmeticNonpositiveV1 L :=
  rh_iff_windows_above_thirteen_sixteenths window1316

end AEGIS.Junction1316V1

#print axioms AEGIS.Junction1316V1.window1316
#print axioms AEGIS.Junction1316V1.window_le_13_16
#print axioms AEGIS.Junction1316V1.rh_iff_windows_above_13_16
