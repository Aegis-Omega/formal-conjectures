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

import VortexGRHV1
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Convex

/-!
# Conditional theorem for ζ itself: a Chebyshev error bound excludes zeros

`zeta_zero_free_of_psi`: if `ψ(n) − n = O(n^θ)` with `0 ≤ θ` (ψ(n) = ∑_{k ≤ n} Λ(k)),
then `ζ(s) ≠ 0` for every `s` with `Re s > θ`. With θ = 1/2 + ε for every ε > 0 this is RH.

This is the classical (Landau) direction "error bound ⇒ no zeros", machine-checked.
It is NOT a proof of RH: the hypothesis is equivalent to RH, and the converse is not formalized here.

Method: on `U = {Re s > θ} \ {1}` (preconnected: union of four convex pieces), `ζ` is analytic,
`F(s) = s·𝓜S(−s) + ζ(s)` with `S` the partial sums of `Λ − 1` is analytic, and `ζ·F = −ζ'`
holds for `Re s > 1` hence on `U` by the identity theorem; the analytic-order argument
(`CleanRH.VortexGRHCoreV1`) forbids zeros. The point `s = 1` and `Re s ≥ 1` use Mathlib's
`riemannZeta_ne_zero_of_one_le_re`.
-/

namespace VortexIdeas

open Filter Finset ArithmeticFunction Asymptotics Complex
open scoped LSeries.notation

/-- `Λ − 1`, whose partial sums are `ψ(n) − n`. -/
noncomputable def lam1 : ℕ → ℂ := ↗Λ - 1

lemma lam1_summable {z : ℂ} (hz : 1 < z.re) : LSeriesSummable lam1 z :=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt hz).sub (LSeriesSummable_one_iff.2 hz)

lemma lam1_LSeries {z : ℂ} (hz : 1 < z.re) :
    LSeries lam1 z = -deriv riemannZeta z / riemannZeta z - riemannZeta z := by
  rw [lam1, LSeries_sub (ArithmeticFunction.LSeriesSummable_vonMangoldt hz)
    (LSeriesSummable_one_iff.2 hz), ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz,
    LSeries_one_eq_riemannZeta hz]

lemma lam1_sum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, lam1 k = (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ)) - n := by
  simp [lam1, Finset.sum_sub_distrib]

lemma zeta_eq_near {z : ℂ} (hz : 1 < z.re) (Fz : ℂ) (hF : Fz = LSeries lam1 z) :
    riemannZeta z * (Fz + riemannZeta z) + deriv riemannZeta z = 0 := by
  have hne := riemannZeta_ne_zero_of_one_lt_re hz
  rw [hF, lam1_LSeries hz]
  field_simp
  ring

theorem zeta_zero_free_of_psi {θ : ℝ} (hθ : 0 ≤ θ)
    (hψ : (fun n : ℕ ↦ (∑ k ∈ Icc 1 n, (Λ k : ℂ)) - n) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push Not at h1
  have hθ1 : θ < 1 := hs.trans h1
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, lam1 k) =O[atTop] fun n ↦ (n : ℝ) ^ θ :=
    hψ.congr_left fun n => (lam1_sum n).symm
  set U : Set ℂ := {z | θ < z.re} \ {1} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hUc : IsPreconnected U := by
    have hA : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
    have hB : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | 0 < z.im}) :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_gt 0)).isPreconnected
    have hC : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | z.im < 0}) :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_lt 0)).isPreconnected
    have hD : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | z.re < 1}) :=
      ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_re_lt 1)).isPreconnected
    have m1 : (⟨2, 1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} := show (1 : ℝ) < 2 by norm_num
    have m2 : (⟨2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
      ⟨show θ < 2 by linarith, show (0 : ℝ) < 1 by norm_num⟩
    have m3 : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} := show (1 : ℝ) < 2 by norm_num
    have m4 : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | z.im < 0} :=
      ⟨show θ < 2 by linarith, show (-1 : ℝ) < 0 by norm_num⟩
    have m5 : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
      ⟨show θ < (θ + 1) / 2 by linarith, show (0 : ℝ) < 1 by norm_num⟩
    have m6 : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | z.re < 1} :=
      ⟨show θ < (θ + 1) / 2 by linarith, show (θ + 1) / 2 < 1 by linarith⟩
    have hAB := hA.union _ m1 m2 hB
    have m3' : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} := Or.inl m3
    have hABC := hAB.union _ m3' m4 hC
    have m5' : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ ({z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im}) ∪
        {z : ℂ | θ < z.re} ∩ {z | z.im < 0} := Or.inl (Or.inr m5)
    have hABCD := hABC.union' ⟨_, m5', m6⟩ hD
    convert hABCD using 1
    ext z
    simp only [hU, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hz, hz1⟩
      rcases lt_trichotomy z.im 0 with h | h | h
      · left; right; exact ⟨hz, h⟩
      · rcases lt_or_gt_of_ne (show z.re ≠ 1 from fun hr => hz1 (Complex.ext (by simpa using hr)
          (by simpa using h))) with h' | h'
        · right; exact ⟨hz, h'⟩
        · left; left; left; exact h'
      · left; left; right; exact ⟨hz, h⟩
    · rintro (((h | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
      · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩
      · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩
      · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩
      · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩
  have hLa : AnalyticOnNhd ℂ riemannZeta U := by
    have : DifferentiableOn ℂ riemannZeta U :=
      fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
    exact this.analyticOnNhd hUo
  have hFa : AnalyticOnNhd ℂ (fun z => CleanRH.VortexGRHV1.F lam1 z + riemannZeta z) U := by
    have : DifferentiableOn ℂ (fun z => CleanRH.VortexGRHV1.F lam1 z + riemannZeta z) U :=
      fun z hz => ((CleanRH.VortexGRHV1.F_differentiableAt lam1 hθ hO hz.1).add
        (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
    exact this.analyticOnNhd hUo
  have hha : AnalyticOnNhd ℂ (fun z => riemannZeta z * (CleanRH.VortexGRHV1.F lam1 z + riemannZeta z)
      + deriv riemannZeta z) U := (hLa.mul hFa).add hLa.deriv
  have hre1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hmem : (2 + θ : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp; linarith
  have hmemU : (2 + θ : ℂ) ∈ U := ⟨by simp, fun e => by
    have := congrArg Complex.re e; simp at this; linarith⟩
  have hnear : (fun z => riemannZeta z * (CleanRH.VortexGRHV1.F lam1 z + riemannZeta z)
      + deriv riemannZeta z) =ᶠ[nhds (2 + θ : ℂ)] 0 := by
    filter_upwards [hre1.mem_nhds hmem] with z hz
    have hz' : 1 < z.re := hz
    exact zeta_eq_near hz' _ (CleanRH.VortexGRHV1.F_eq_LSeries lam1 hθ hO (by linarith)
      (lam1_summable hz'))
  have hzero := hha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hmemU hnear
  have hEq : ∀ z ∈ U, riemannZeta z * (CleanRH.VortexGRHV1.F lam1 z + riemannZeta z) =
      -deriv riemannZeta z := by
    intro z hz
    have h0 := hzero hz
    simp only [Pi.zero_apply] at h0
    linear_combination h0
  have hz₁ : riemannZeta (2 + θ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hmem
  exact CleanRH.VortexGRHCoreV1.zero_free_of_mul_eq_neg_deriv hUo hUc hLa hFa hmemU hz₁ hEq s
    ⟨hs, fun e => by rw [e] at h1; simp at h1⟩

end VortexIdeas

#print axioms VortexIdeas.zeta_zero_free_of_psi
