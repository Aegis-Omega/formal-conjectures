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

import WindowFirstFallV1

/-!
Left-closedness of the Weil windows from an approximation by tests in strictly
smaller windows. The limit step is the same closed-half-line argument as
`AEGIS.RHCertifiedApproximationV1.arithmetic_nonpositive_of_certified_limit`.
The convergence of the explicit side along the approximating tests is the
explicit hypothesis `WindowApproxAt`; it is not proved here.
-/

open Filter Topology AEGIS.WeilWindowExhaustionV1

namespace AEGIS.LeftClosedReductionV1

/-- Every admissible test of window `Ls` is a limit, in the value of the
explicit side, of admissible tests of windows strictly below `Ls`. -/
def WindowApproxAt (Ls : ℝ) : Prop :=
  ∀ g : WeilCompactSmoothGV1, WeilMomentConditionsV1 g → LogWindowContainsV1 g Ls →
    ∃ (p : ℕ → WeilCompactSmoothGV1) (L : ℕ → ℝ),
      (∀ n, L n < Ls) ∧ (∀ n, WeilMomentConditionsV1 (p n)) ∧
      (∀ n, LogWindowContainsV1 (p n) (L n)) ∧
      Tendsto (fun n => (WeilExplicitRightSideV1 (WeilAutocorrelationV1 (p n))).re) atTop
        (𝓝 (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re)

theorem leftClosedAt_of_approx {Ls : ℝ} (h : WindowApproxAt Ls) :
    AEGIS.WindowFirstFallV1.LeftClosedAt Ls := by
  intro hbelow g hm hw
  obtain ⟨p, L, hL, hpm, hpw, hlim⟩ := h g hm hw
  exact isClosed_Iic.mem_of_tendsto hlim
    (Eventually.of_forall fun n => hbelow (L n) (hL n) (p n) (hpm n) (hpw n))

/-- With approximation at every point, the first fall point is itself good. -/
theorem first_fall_closed_of_approx {L0 : ℝ} (h0 : WindowArithmeticNonpositiveV1 L0)
    (ha : ∀ Ls, WindowApproxAt Ls) :
    (∀ L, WindowArithmeticNonpositiveV1 L) ∨ ∃ Ls, L0 ≤ Ls ∧
      (∀ L, L ≤ Ls → WindowArithmeticNonpositiveV1 L) ∧
      (∀ L, Ls < L → ¬ WindowArithmeticNonpositiveV1 L) :=
  AEGIS.WindowFirstFallV1.first_fall_closed h0 fun Ls => leftClosedAt_of_approx (ha Ls)

end AEGIS.LeftClosedReductionV1

#print axioms AEGIS.LeftClosedReductionV1.leftClosedAt_of_approx
#print axioms AEGIS.LeftClosedReductionV1.first_fall_closed_of_approx
