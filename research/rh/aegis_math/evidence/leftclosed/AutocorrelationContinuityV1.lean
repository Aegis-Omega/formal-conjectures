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

import ExplicitContinuityV1
import AutocorrelationBoundsV1

/-!
The explicit side of the autocorrelation converges along any sequence of tests
with a common support interval `[α, β] ⊂ (0, ∞)`, a common sup bound, a common
Lipschitz constant and pointwise convergence.
-/

open Filter Topology

namespace AEGIS.AutocorrelationContinuityV1
open AEGIS.AutocorrelationBoundsV1

theorem tendsto_explicit_AC {h : ℕ → ℝ → ℂ} {H : ℝ → ℂ} {α β S K : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hc : ∀ n, Continuous (h n))
    (hz : ∀ n x, x < α ∨ β < x → h n x = 0) (hS : ∀ n x, ‖h n x‖ ≤ S)
    (hK : ∀ n x y, ‖h n x - h n y‖ ≤ K * |x - y|)
    (hpt : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (H x))) :
    Tendsto (fun n => WeilExplicitRightSideV1 (AC (h n))) atTop
      (𝓝 (WeilExplicitRightSideV1 (AC H))) := by
  set R := max 2 (β / α)
  have hR : (2 : ℝ) ≤ R := le_max_left _ _
  have hβα : β / α ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  refine AEGIS.ExplicitContinuityV1.tendsto_explicitRightSide (R := R)
    (S := S ^ 2 * (β - α)) (K := K * S * β * (β - α)) hR
    (fun n => ac_continuous hα hαβ (hc n) (hz n) (hS n) (hK n))
    (fun n x hx => ac_hi hα (hz n) (lt_of_le_of_lt hβα hx))
    (fun n x hx0 hx => ac_lo hα (hz n) hx0 (by
      have hb : 0 < β := lt_of_lt_of_le hα hαβ
      calc x < R⁻¹ := hx
        _ ≤ (β / α)⁻¹ := inv_anti₀ (by positivity) hβα
        _ = α / β := inv_div β α))
    (fun n x => ac_norm_le hα hαβ (hz n) (hS n) x)
    (fun n x y => ac_lipschitz hα hαβ (hc n) (hz n) (hS n) (hK n) x y)
    (ac_tendsto hα hc hz hS hpt)

end AEGIS.AutocorrelationContinuityV1

#print axioms AEGIS.AutocorrelationContinuityV1.tendsto_explicit_AC
