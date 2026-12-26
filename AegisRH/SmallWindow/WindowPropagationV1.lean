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

import RHSmallWindowProducerV1

/-!
Window propagation (the open direction of the window route).

`windowArithmeticNonpositive_mono_v1` carries a wide window to a narrow one.
This file states the opposite step as a `Prop`: nonpositivity on a window of
width `L ≥ L₀` carries to width `λ L` for a fixed `λ > 1`. It proves, with no
open hypothesis, that this step together with one proved window gives every
window, hence `WeilCompactSmoothNegativityV1`. With the proved window `1/64`
of `RHSmallWindowProducerV1`, propagation from `1/64` is the only input left.

`WindowPropagationV1` itself is NOT proved here.
-/

set_option autoImplicit false
noncomputable section

namespace AEGIS.WindowPropagationV1

open AEGIS.WeilWindowExhaustionV1 AEGIS.WeilLogCoordinateIsometryV21
open AEGIS.RHSmallWindowProducerV1

/-- Propagation: nonpositivity on a window of width `L ≥ L₀` carries to `λ L`. -/
def WindowPropagationV1 (lam L₀ : ℝ) : Prop :=
  ∀ L : ℝ, L₀ ≤ L → WindowArithmeticNonpositiveV1 L →
    WindowArithmeticNonpositiveV1 (lam * L)

/-- From one window, propagation reaches every width `λ^k L₀`. -/
theorem windows_pow {lam L₀ : ℝ} (hlam : 1 ≤ lam) (hL₀ : 0 < L₀)
    (hp : WindowPropagationV1 lam L₀) (h0 : WindowArithmeticNonpositiveV1 L₀) :
    ∀ k : ℕ, WindowArithmeticNonpositiveV1 (lam ^ k * L₀) := by
  intro k
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have hle : L₀ ≤ lam ^ k * L₀ := le_mul_of_one_le_left hL₀.le (one_le_pow₀ hlam)
    have h := hp _ hle ih
    rwa [pow_succ, mul_comm (lam ^ k) lam, mul_assoc]

/-- One window plus propagation with `λ > 1` gives every positive window. -/
theorem all_windows_of_propagation {lam L₀ : ℝ} (hlam : 1 < lam) (hL₀ : 0 < L₀)
    (hp : WindowPropagationV1 lam L₀) (h0 : WindowArithmeticNonpositiveV1 L₀) :
    ∀ L : ℝ, 0 < L → WindowArithmeticNonpositiveV1 L := by
  intro L _
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L / L₀) hlam
  rw [div_lt_iff₀ hL₀] at hk
  exact windowArithmeticNonpositive_mono_v1 hk.le (windows_pow hlam.le hL₀ hp h0 k)

/-- The same, as the repository's global negativity predicate. -/
theorem negativity_of_propagation {lam L₀ : ℝ} (hlam : 1 < lam) (hL₀ : 0 < L₀)
    (hp : WindowPropagationV1 lam L₀) (h0 : WindowArithmeticNonpositiveV1 L₀) :
    WeilCompactSmoothNegativityV1 :=
  weil_compact_smooth_negativity_iff_all_windows_v1.mpr
    (all_windows_of_propagation hlam hL₀ hp h0)

/-- Starting from the proved window `1/64`, propagation is the only input. -/
theorem negativity_of_propagation_from_one_over_64 {lam : ℝ} (hlam : 1 < lam)
    (hp : WindowPropagationV1 lam (1 / 64)) : WeilCompactSmoothNegativityV1 :=
  negativity_of_propagation hlam (by norm_num) hp windowArithmeticNonpositive_one_over_64_v1

end AEGIS.WindowPropagationV1

#print axioms AEGIS.WindowPropagationV1.windows_pow
#print axioms AEGIS.WindowPropagationV1.all_windows_of_propagation
#print axioms AEGIS.WindowPropagationV1.negativity_of_propagation
#print axioms AEGIS.WindowPropagationV1.negativity_of_propagation_from_one_over_64
