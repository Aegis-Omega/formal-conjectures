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
import CvSWindowL138GramV1

/-!
# The Lean interface of the 13/8 window (half-width 13/16) for the Gram side

Conditional only: the Gram premises `hfin`, `hlow` (with the same `ε`, `lam`, `Brow`) are explicit arguments.
The window theorem is taken from `CvSSharpMomentWindowV1` (statement text-identical to the pin's
`CvSActualMomentWindowJoin2V1`, whose import closure is not available here: canonical import UNKNOWN).
Not a closed window; not RH.
-/

namespace AEGIS.CvSWindowL138InterfaceV1

open AEGIS.CvSWindowL138ProbeV1 AEGIS.CvSWindowL138GramV1

/-- The boundary data of the window is the shared `dR`, cast to `ℂ` (no transport, definitional). -/
theorem dC_eq_dR (l : Fin 4) :
    AEGIS.CvSNoSlackCoreL138V1.dC l = ((AEGIS.CvSNoSlackCoreL138V1.dR l : ℚ) : ℂ) := rfl

/-- The centres of the 719 atoms, `i ↦ i − 359`. -/
theorem center_eq (i : Fin 719) : center i = (i.val : ℤ) - 359 := rfl

/-- **Conditional window, half-width 13/16**: the Gram premises are the only open arguments. -/
alias window_13_16_of_gram := window_L138_of_gram

/-- The same, after `Brow := rowBudget lam`, `ε := 7/5`: one open matrix inequality. -/
alias window_13_16_of_hB := window_L138_of_hB

end AEGIS.CvSWindowL138InterfaceV1

set_option pp.funBinderTypes true
set_option pp.numericTypes true
#check @AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_gram
#check @AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_hB
#print AEGIS.CvSWindowL138GramV1.rowBudget
#print AEGIS.CvSWindowL138GramV1.lowForm
#check @AEGIS.CvSWindowL138GramV1.hlow_of_hB
#print axioms AEGIS.CvSWindowL138InterfaceV1.dC_eq_dR
#print axioms AEGIS.CvSWindowL138InterfaceV1.center_eq
#print axioms AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_gram
#print axioms AEGIS.CvSWindowL138InterfaceV1.window_13_16_of_hB
