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

import VortexGRHCoreV1
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Conditional zero-free half-plane from a partial-sum bound

Generic statement (no specific coefficients): let `L : ℂ → ℂ` be entire, and let `f : ℕ → ℂ` be the
coefficients of `−L'/L` on `Re s > 1`, i.e. `LSeries f s = −L'(s)/L(s)` there. If the partial sums
`∑_{k ≤ n} f k = O(n^θ)` with `0 ≤ θ`, then `L(s) ≠ 0` for every `s` with `θ < Re s`.

Route: the Abel/Mellin integral `F(s) = s ∫₁^∞ S(t) t^{-(s+1)} dt` is holomorphic on `Re s > θ`,
equals `LSeries f` on `Re s > 1`, so `L·F = −L'` there; by the identity theorem on the connected
half-plane it holds on `Re s > θ`, and `VortexGRHCoreV1` excludes zeros.
(For a Dirichlet character `χ ≠ 1` the coefficients are `χ(n)` times the prime-power logarithm
weight; that instantiation is done outside this guarded directory.)
-/

namespace CleanRH.VortexGRHV1

open Filter Topology Complex Finset MeasureTheory Asymptotics

variable (f : ℕ → ℂ)

/-- Partial sums `S(t) = ∑_{1 ≤ k ≤ ⌊t⌋} f k`. -/
noncomputable def S (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, f k

/-- The continued L-series `F(s) = s · 𝓜S(−s)`. -/
noncomputable def F (s : ℂ) : ℂ := s * mellin (S f) (-s)

theorem locInt : LocallyIntegrableOn (S f) (Set.Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc f (m := 1) (le_refl (0:ℝ))
    (g := fun _ => (1 : ℂ)) (continuousOn_const.locallyIntegrableOn measurableSet_Ici)
  unfold S; simpa using h.mono_set Set.Ioi_subset_Ici_self

variable {θ : ℝ}

theorem S_bigO (hθ : 0 ≤ θ) (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    S f =O[atTop] (· ^ (-(-θ))) := by
  simp only [neg_neg]
  exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
    isEquivalent_nat_floor.isBigO.rpow hθ (eventually_ge_atTop 0)

theorem S_bot (b : ℝ) : S f =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  simp [S, Nat.floor_eq_zero.2 ht.2]

theorem F_differentiableAt (hθ : 0 ≤ θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) : DifferentiableAt ℂ (F f) s := by
  have hm : DifferentiableAt ℂ (mellin (S f)) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (a := -θ) (b := -s.re - 1) (locInt f)
      (S_bigO f hθ hO) (by simp; linarith) (S_bot f _) (by simp)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

theorem F_eq_LSeries (hθ : 0 ≤ θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ θ)
    {s : ℂ} (hθs : θ < s.re) (hS : LSeriesSummable f s) : F f s = LSeries f s := by
  rw [LSeries_eq_mul_integral _ hθ hθs hS hO, F, mellin]
  congr 1
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [(Set.countable_singleton (1:ℝ)).ae_notMem MeasureTheory.volume] with t ht
  have ht1' : t ≠ 1 := ht
  by_cases ht1 : 1 < t
  · have ht0 : (0:ℝ) < t := by linarith
    simp only [Set.indicator, Set.mem_Ioi, ht1, ht0, if_true, S, smul_eq_mul]
    rw [mul_comm]; congr 2; ring
  · have hlt : t < 1 := lt_of_le_of_ne (le_of_not_gt ht1) ht1'
    by_cases ht0 : 0 < t
    · simp [Set.indicator, ht1, ht0, S, Nat.floor_eq_zero.2 hlt]
    · simp [Set.indicator, ht1, ht0]

/-- **Conditional zero-free half-plane.** -/
theorem zero_free_of_partial_sums {G : ℂ → ℂ} (hL : Differentiable ℂ G) (hθ : 0 ≤ θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ θ)
    (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable f s)
    (hne : ∀ s : ℂ, 1 < s.re → G s ≠ 0)
    (hid : ∀ s : ℂ, 1 < s.re → LSeries f s = -deriv G s / G s) :
    ∀ s : ℂ, θ < s.re → G s ≠ 0 := by
  have hUo : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected {s : ℂ | θ < s.re} := (convex_halfSpace_re_gt θ).isPreconnected
  have hLa : AnalyticOnNhd ℂ G {s : ℂ | θ < s.re} :=
    fun z _ => (hL.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hFa : AnalyticOnNhd ℂ (F f) {s : ℂ | θ < s.re} := by
    have : DifferentiableOn ℂ (F f) {s : ℂ | θ < s.re} :=
      fun z hz => (F_differentiableAt f hθ hO hz).differentiableWithinAt
    exact this.analyticOnNhd hUo
  have hha : AnalyticOnNhd ℂ (fun s => G s * F f s + deriv G s) {s : ℂ | θ < s.re} :=
    (hLa.mul hFa).add hLa.deriv
  have hre1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hmem : (2 + θ : ℂ) ∈ {s : ℂ | 1 < s.re} := by simp; linarith
  have hmemU : (2 + θ : ℂ) ∈ {s : ℂ | θ < s.re} := by simp
  have hnear : (fun s => G s * F f s + deriv G s) =ᶠ[𝓝 (2 + θ : ℂ)] 0 := by
    filter_upwards [hre1.mem_nhds hmem, hUo.mem_nhds hmemU] with s hs hθs
    have hs' : 1 < s.re := hs
    rw [F_eq_LSeries f hθ hO hθs (hsum s hs'), hid s hs']
    field_simp [hne s hs']
    simp
  have hzero := hha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hmemU hnear
  have hEq : ∀ s ∈ {s : ℂ | θ < s.re}, G s * F f s = -deriv G s := by
    intro s hs
    have h0 : G s * F f s + deriv G s = 0 := by simpa using hzero hs
    linear_combination h0
  have hz₁ : G (2 + θ : ℂ) ≠ 0 := hne _ hmem
  exact fun s hs => CleanRH.VortexGRHCoreV1.zero_free_of_mul_eq_neg_deriv hUo hUc hLa hFa
    hmemU hz₁ hEq s hs

end CleanRH.VortexGRHV1

#print axioms CleanRH.VortexGRHV1.zero_free_of_partial_sums
