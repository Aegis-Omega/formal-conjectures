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

import RHCanonicalFarSignedBoundV1
import RHCanonicalBlockBudgetV1

/-!
# The one-macro case of the canonical route (`d.n / 64 = 0`)

`RHCanonicalPrimePayV1` needs at least two macros. With a single macro there
are no near and no far pairs, so the canonical identity collapses to
`Re W = P − R` exactly, and the Weil sign is equivalent to `P ≤ R`.
With the proven reserve `R ≥ E/10`, `P ≤ E/10` suffices.
This covers only packets with fewer than 64 fine atoms; it does not prove RH
and does not close the 13/8 window.
-/

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalOneMacroV1

open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1

variable {L : ℝ} {g : WeilCompactSmoothGV1} (d : FineLocalization L g)

theorem one_macro_far_zero (h : d.n / 64 = 0) : macroFarArchSum d = 0 := by
  unfold macroFarArchSum
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c hc => ?_
  exfalso
  have hd := (Finset.mem_filter.mp hc).2
  have hb := b.isLt
  have hc' := c.isLt
  unfold Nat.dist at hd
  omega

theorem one_macro_near_zero (h : d.n / 64 = 0) : macroNearArchSum d = 0 := by
  unfold macroNearArchSum
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c hc => ?_
  exfalso
  have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hc).1).1
  have hb := b.isLt
  have hc' := c.isLt
  exact hne (Fin.ext (by omega))

/-- Exact: with one macro, `Re W = P − R`. -/
theorem one_macro_weil_eq (h : d.n / 64 = 0) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re =
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re - macroDiagonalReserve d := by
  rw [canonical_macro_near_far_arithmetic_identity d, one_macro_far_zero d h,
    one_macro_near_zero d h]
  ring

/-- With one macro, the Weil sign is exactly `P ≤ R`. -/
theorem one_macro_weil_sign_iff (h : d.n / 64 = 0) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 ↔
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re ≤ macroDiagonalReserve d := by
  rw [one_macro_weil_eq d h]
  constructor <;> intro hh <;> linarith

/-- With one macro, `P ≤ E/10` suffices for the Weil sign. -/
theorem one_macro_sign_of_prime (h : d.n / 64 = 0)
    (hP : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re ≤ (1 / 10 : ℝ) * macroEnergy d) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 :=
  (one_macro_weil_sign_iff d h).2
    (hP.trans (AEGIS.RHCanonicalBlockBudgetV1.canonical_macro_diagonal_budget d))

end AEGIS.RHCanonicalOneMacroV1

#print axioms AEGIS.RHCanonicalOneMacroV1.one_macro_weil_eq
#print axioms AEGIS.RHCanonicalOneMacroV1.one_macro_weil_sign_iff
#print axioms AEGIS.RHCanonicalOneMacroV1.one_macro_sign_of_prime
