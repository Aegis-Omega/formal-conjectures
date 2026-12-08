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

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

/-!
# Zero-exclusion core

If on an open preconnected set `U` two analytic functions satisfy `L · F = −L'` and `L` is not
identically zero, then `L` has no zero in `U`. (At a zero of order `n`, the left side vanishes to
order `≥ n` and the right side to order exactly `n − 1`.)

This is the step that turns "the von Mangoldt series `F = −L'/L` continues analytically to `U`"
into "`L` has no zeros in `U`".
-/

namespace CleanRH.VortexGRHCoreV1

open Filter Topology

theorem zero_free_of_mul_eq_neg_deriv {U : Set ℂ} (hU : IsOpen U) (hpc : IsPreconnected U)
    {L F : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L U) (hF : AnalyticOnNhd ℂ F U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hLz₁ : L z₁ ≠ 0)
    (hEq : ∀ s ∈ U, L s * F s = -deriv L s) :
    ∀ ρ ∈ U, L ρ ≠ 0 := by
  intro ρ hρ h0
  have hLρ : AnalyticAt ℂ L ρ := hL ρ hρ
  have hFρ : AnalyticAt ℂ F ρ := hF ρ hρ
  have hfin : analyticOrderAt L ρ ≠ ⊤ := by
    refine hL.analyticOrderAt_ne_top_of_isPreconnected hpc hz₁ hρ ?_
    rw [(hL z₁ hz₁).analyticOrderAt_eq_zero.2 hLz₁]; exact ENat.zero_ne_top
  -- order of deriv L
  have hd : analyticOrderAt (deriv L) ρ + 1 = analyticOrderAt L ρ := by
    have := hLρ.analyticOrderAt_deriv_add_one
    simpa [h0] using this
  -- L * F = -deriv L near ρ
  have hev : (L * F) =ᶠ[𝓝 ρ] (-deriv L) :=
    Filter.eventually_of_mem (hU.mem_nhds hρ) (fun s hs => by simpa using hEq s hs)
  have hm : analyticOrderAt L ρ + analyticOrderAt F ρ = analyticOrderAt (deriv L) ρ := by
    rw [← analyticOrderAt_mul hLρ hFρ, analyticOrderAt_congr hev, analyticOrderAt_neg]
  -- a + b + 1 = a with a finite is impossible
  have key : analyticOrderAt L ρ + analyticOrderAt F ρ + 1 = analyticOrderAt L ρ := by
    rw [hm, hd]
  generalize analyticOrderAt L ρ = a at key hfin
  generalize analyticOrderAt F ρ = b at key
  lift a to ℕ using hfin
  cases b with
  | top => simp at key
  | coe b =>
    have : ((a + b + 1 : ℕ) : ℕ∞) = (a : ℕ∞) := by exact_mod_cast key
    have := Nat.cast_injective this
    omega

end CleanRH.VortexGRHCoreV1

#print axioms CleanRH.VortexGRHCoreV1.zero_free_of_mul_eq_neg_deriv
