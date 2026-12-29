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

import VortexHypothesisV1
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# AEGIS Ω — Vortex Rotation-Dilation Principle (VRDP), formal layer

Dilation defect `b(n) = Λ(n) − 2·[2 ∣ n]·Λ(n/2)`.
For the vortex cycle `a_j = 2^j mod 9` the defect `D_j(x) = ψ(2x; a_{j+1}) − 2ψ(x; a_j)` is the
class sum of `b` (`classSum_dil`). Results:

* `parseval`: `∑_χ |B_χ(n)|² = 6 · ∑_a |classSum b n a|²` (six Fourier modes, `B_χ = ∑ χ·b`).
* `LSeries_twist_b`: for `Re s > 1`, `∑ χ(n) b(n) n^{-s} = (1 − 2χ(2)·2^{-s}) · (−L'/L)(s, χ)`.
* `factor_ne_zero`: that factor vanishes only on `Re s = 1`.
* `mode_zero_free` / `zeta_zero_free_of_mode`: a power bound `O(n^θ)` on any single mode forces
  the corresponding L-function (ζ for the principal mode) to be zero-free on `Re s > θ`.

Consequence (the obstruction): an unconditional power saving for the VRDP partial sums is at
least as strong as a zero-free strip `Re s > θ`, which is not known for any `θ < 1`.
-/

namespace VortexIdeas.VortexDilationV1

open Filter Finset ArithmeticFunction Asymptotics Complex
open scoped LSeries.notation

/-- Dilation defect `b(n) = Λ(n) − 2·[2 ∣ n]·Λ(n/2)`. -/
noncomputable def b (n : ℕ) : ℂ := (Λ n : ℂ) - 2 * (if 2 ∣ n then (Λ (n / 2) : ℂ) else 0)

/-- Class sum `∑_{k ≤ n, k ≡ a (9)} g(k)`. -/
noncomputable def classSum (g : ℕ → ℂ) (n : ℕ) (a : ZMod 9) : ℂ :=
  ∑ k ∈ Icc 1 n, if (k : ZMod 9) = a then g k else 0

/-- Generic dilation of a partial sum: the even terms of `g(k/2)` up to `n` are `g` up to `n/2`. -/
lemma dil_sum (g : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, (if 2 ∣ k then g (k / 2) else 0) = ∑ j ∈ Icc 1 (n / 2), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : ¬ 2 ∣ m + m + 1 := by omega
      have h2 : (m + m + 1) / 2 = (m + m) / 2 := by omega
      simp [h1, h2]
    · have h1 : 2 ∣ 2 * m + 1 + 1 := ⟨m + 1, by ring⟩
      have h2 : (2 * m + 1 + 1) / 2 = (2 * m + 1) / 2 + 1 := by omega
      rw [if_pos h1, h2, Finset.sum_Icc_succ_top (by omega)]

lemma two_mul_inj : ∀ x y : ZMod 9, 2 * x = 2 * y → x = y := by decide

/-- **VRDP defect = class sum of `b`**: `D(x) = ψ(2x; 2a) − 2ψ(x; a)` with `x = m`. -/
theorem classSum_dil (m : ℕ) (a : ZMod 9) :
    classSum b (2 * m) (2 * a) = psiClass (2 * m) (2 * a) - 2 * psiClass m a := by
  have hd : ∑ k ∈ Icc 1 (2 * m), (if (k : ZMod 9) = 2 * a then
      (if 2 ∣ k then (Λ (k / 2) : ℂ) else 0) else 0) =
      ∑ k ∈ Icc 1 (2 * m), (if 2 ∣ k then
        (if ((k / 2 : ℕ) : ZMod 9) = a then (Λ (k / 2) : ℂ) else 0) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h2 : 2 ∣ k
    · obtain ⟨j, rfl⟩ := h2
      have hj : 2 * j / 2 = j := by omega
      have : ((2 * j : ℕ) : ZMod 9) = 2 * a ↔ (j : ZMod 9) = a := by
        push_cast; exact ⟨two_mul_inj _ _, fun h => by rw [h]⟩
      simp only [dvd_mul_right, if_true, hj]
      by_cases h : (j : ZMod 9) = a
      · rw [if_pos (this.2 h), if_pos h]
      · rw [if_neg (fun e => h (this.1 e)), if_neg h]
    · simp [h2]
  have hsplit : classSum b (2 * m) (2 * a) = psiClass (2 * m) (2 * a) - 2 * ∑ k ∈ Icc 1 (2 * m),
      (if (k : ZMod 9) = 2 * a then (if 2 ∣ k then (Λ (k / 2) : ℂ) else 0) else 0) := by
    simp only [classSum, psiClass, b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsplit, hd, dil_sum (fun j => if (j : ZMod 9) = a then (Λ j : ℂ) else 0),
    show 2 * m / 2 = m by omega]
  rfl

/-! ## Six Fourier modes (Parseval over the vortex cycle) -/

/-- A mode is a rotation of the vortex class sums. -/
theorem mode_eq (χ : DirichletCharacter ℂ 9) (g : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, χ k * g k = ∑ a : (ZMod 9)ˣ, χ a * classSum g n a := by
  simp_rw [classSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_zero]
  by_cases hk : IsUnit (k : ZMod 9)
  · rw [Finset.sum_eq_single hk.unit]
    · simp
    · intro c _ hc; rw [if_neg]; intro h; exact hc (Units.ext (by simp [← h]))
    · simp
  · have : χ (k : ZMod 9) = 0 := χ.map_nonunit hk
    simp only [this, zero_mul]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    rw [if_neg]; intro h; rw [h] at hk; exact hk c.isUnit

lemma star_char_unit (χ : DirichletCharacter ℂ 9) (c : (ZMod 9)ˣ) :
    star (χ c) = χ ((c : ZMod 9)⁻¹) := by
  rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

lemma orth (a c : (ZMod 9)ˣ) :
    ∑ χ : DirichletCharacter ℂ 9, χ a * star (χ c) = if a = c then 6 else 0 := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit (a : ZMod 9)
  have h9 : Nat.totient 9 = 6 := by
    rw [show (9 : ℕ) = 3 ^ (1 + 1) from rfl, Nat.totient_prime_pow_succ Nat.prime_three]; norm_num
  rw [Finset.sum_congr rfl fun χ _ => by rw [star_char_unit, mul_comm], h, h9]
  by_cases hac : a = c
  · subst hac; simp
  · have : (c : ZMod 9) ≠ a := fun e => hac (Units.ext e.symm)
    simp [hac, this]

/-- **Parseval for the vortex cycle**: `∑_χ |B_χ|² = 6 ∑_a |classSum a|²`. -/
theorem parseval (g : ℕ → ℂ) (n : ℕ) :
    ∑ χ : DirichletCharacter ℂ 9, (∑ k ∈ Icc 1 n, χ k * g k) * star (∑ k ∈ Icc 1 n, χ k * g k) =
      6 * ∑ a : (ZMod 9)ˣ, classSum g n a * star (classSum g n a) := by
  have h1 : ∀ χ : DirichletCharacter ℂ 9,
      (∑ k ∈ Icc 1 n, χ k * g k) * star (∑ k ∈ Icc 1 n, χ k * g k) =
      ∑ a : (ZMod 9)ˣ, ∑ c : (ZMod 9)ˣ,
        (classSum g n a * star (classSum g n c)) * (χ a * star (χ c)) := by
    intro χ
    rw [mode_eq χ g n, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [star_mul']; ring
  rw [Finset.sum_congr rfl fun χ _ => h1 χ]
  calc _ = ∑ a : (ZMod 9)ˣ, ∑ c : (ZMod 9)ˣ, ∑ χ : DirichletCharacter ℂ 9,
        (classSum g n a * star (classSum g n c)) * (χ a * star (χ c)) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a : (ZMod 9)ˣ, ∑ c : (ZMod 9)ˣ,
        (classSum g n a * star (classSum g n c)) * (if a = c then 6 else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by
            rw [← Finset.mul_sum, orth]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
      simp [mul_comm]

/-! ## Dirichlet series of the defect -/

/-- Dilation `n ↦ [2 ∣ n] f(n/2)`. -/
noncomputable def dil (f : ℕ → ℂ) (n : ℕ) : ℂ := if 2 ∣ n then f (n / 2) else 0

lemma two_cpow_ne (s : ℂ) : (2 : ℂ) ^ s ≠ 0 := by
  rw [cpow_def_of_ne_zero two_ne_zero]; exact exp_ne_zero _

lemma term_dil (f : ℕ → ℂ) (s : ℂ) (m : ℕ) :
    LSeries.term (dil f) s (2 * m) = LSeries.term f s m / 2 ^ s := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h2m : 2 * m ≠ 0 := by omega
    rw [LSeries.term_of_ne_zero h2m, LSeries.term_of_ne_zero hm.ne', dil,
      if_pos (dvd_mul_right 2 m), show 2 * m / 2 = m by omega]
    rw [show (((2 * m : ℕ)) : ℂ) = ((2 : ℕ) : ℂ) * (m : ℂ) by push_cast; ring,
      natCast_mul_natCast_cpow, div_div, mul_comm]
    norm_num

lemma term_dil_odd (f : ℕ → ℂ) (s : ℂ) {n : ℕ} (hn : n ∉ Set.range (fun m : ℕ => 2 * m)) :
    LSeries.term (dil f) s n = 0 := by
  have : ¬ 2 ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
  simp [LSeries.term, dil, this]

lemma two_mul_injective : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by
  simp only at h; omega

lemma LSeries_dil (f : ℕ → ℂ) (s : ℂ) : LSeries (dil f) s = LSeries f s / 2 ^ s := by
  have hsupp : Function.support (LSeries.term (dil f) s) ⊆ Set.range (fun m : ℕ => 2 * m) :=
    fun n hn => by by_contra h; exact hn (term_dil_odd f s h)
  rw [LSeries, ← two_mul_injective.tsum_eq hsupp]
  simp_rw [term_dil]
  rw [tsum_div_const]; rfl

lemma summable_dil {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s) : LSeriesSummable (dil f) s := by
  refine (two_mul_injective.summable_iff fun n hn => term_dil_odd f s hn).1 ?_
  have : (LSeries.term (dil f) s ∘ fun m => 2 * m) = fun m => LSeries.term f s m / 2 ^ s :=
    funext (term_dil f s)
  rw [this]; exact h.div_const _

/-- Generic defect: `L(f − 2w·dil f, s) = (1 − 2w·2^{-s})·L(f, s)`. -/
lemma LSeries_defect (f : ℕ → ℂ) (w : ℂ) {s : ℂ} (h : LSeriesSummable f s) :
    LSeries (f - (2 * w) • dil f) s = (1 - 2 * w / 2 ^ s) * LSeries f s := by
  rw [LSeries_sub h ((summable_dil h).smul _), LSeries_smul, LSeries_dil]
  ring

lemma b_eq : b = ↗Λ - (2 * 1 : ℂ) • dil ↗Λ := by
  funext n; simp [b, dil]

lemma twist_b_eq (χ : DirichletCharacter ℂ 9) :
    (fun n : ℕ => χ n * b n) = ↗χ * ↗Λ - (2 * χ 2) • dil (↗χ * ↗Λ) := by
  funext n
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm : 2 * m / 2 = m := by omega
    simp only [b, dil, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, dvd_mul_right,
      if_true, hm]
    push_cast; rw [map_mul]; ring
  · simp [b, dil, h2]

/-- **VRDP Mellin identity** (`Re s > 1`): `∑ χ(n) b(n) n^{-s} = (1 − 2χ(2)/2^s)·(−L'/L)(s, χ)`. -/
theorem LSeries_twist_b (χ : DirichletCharacter ℂ 9) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n * b n) s =
      (1 - 2 * χ 2 / 2 ^ s) * (-deriv (LSeries ↗χ) s / LSeries ↗χ s) := by
  rw [twist_b_eq, LSeries_defect _ _ (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs),
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]

/-- Principal (ζ) form: `∑ b(n) n^{-s} = (1 − 2^{1−s})·(−ζ'/ζ)(s)`. -/
theorem LSeries_b {s : ℂ} (hs : 1 < s.re) :
    LSeries b s = (1 - 2 * 1 / 2 ^ s) * (-deriv riemannZeta s / riemannZeta s) := by
  rw [b_eq, LSeries_defect _ _ (ArithmeticFunction.LSeriesSummable_vonMangoldt hs),
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

/-- **The dilation factor vanishes only on `Re s = 1`.** -/
theorem factor_ne_zero {w : ℂ} (hw : ‖w‖ = 1) {s : ℂ} (hs : s.re ≠ 1) :
    1 - 2 * w / 2 ^ s ≠ 0 := by
  intro h
  rw [sub_eq_zero, eq_div_iff (two_cpow_ne s), one_mul] at h
  have hn : ‖(2 : ℂ) ^ s‖ = 2 := by rw [h, norm_mul, hw]; norm_num
  have hn' : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 2 by norm_num) s
  rw [hn'] at hn
  rcases lt_or_gt_of_ne hs with h1 | h1
  · have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h1
    rw [Real.rpow_one] at this; linarith
  · have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) h1
    rw [Real.rpow_one] at this; linarith

lemma norm_chi_two (χ : DirichletCharacter ℂ 9) : ‖χ 2‖ = 1 := by
  have := χ.unit_norm_eq_one (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 9))
  simpa using this

lemma summable_twist_b (χ : DirichletCharacter ℂ 9) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ => χ n * b n) s := by
  rw [twist_b_eq]
  have h := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  exact h.sub ((summable_dil h).smul _)

lemma summable_b {s : ℂ} (hs : 1 < s.re) : LSeriesSummable b s := by
  rw [b_eq]
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  exact h.sub ((summable_dil h).smul _)

lemma factor_differentiable (w : ℂ) : Differentiable ℂ (fun z : ℂ => 1 - 2 * w / 2 ^ z) := by
  intro z
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ z) z :=
    differentiableAt_id.const_cpow (Or.inl two_ne_zero)
  exact (differentiableAt_const _).sub ((differentiableAt_const _).div h2 (two_cpow_ne z))

/-! ## Transfer: a power bound on one mode clears the strip -/

/-- If `G·F + c·G' = 0` near a point of a preconnected open `U ⊇ {θ < Re < 1}` where `G ≠ 0`,
and the dilation factor `c` is nonzero on the strip, then `G` has no zero in the strip. -/
lemma strip_zero_free {U : Set ℂ} (_hUo : IsOpen U) (hUc : IsPreconnected U) {θ : ℝ}
    (hθ1 : θ < 1) (hSU : ∀ s : ℂ, θ < s.re → s.re < 1 → s ∈ U)
    {G F c : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G U) (hF : AnalyticOnNhd ℂ F U)
    (hc : AnalyticOnNhd ℂ c U) (hcS : ∀ s : ℂ, θ < s.re → s.re < 1 → c s ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hGz₀ : G z₀ ≠ 0)
    (hnear : (fun s => G s * F s + c s * deriv G s) =ᶠ[nhds z₀] 0) :
    ∀ s : ℂ, θ < s.re → s.re < 1 → G s ≠ 0 := by
  set S : Set ℂ := {s | θ < s.re} ∩ {s | s.re < 1} with hS
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hSc : IsPreconnected S :=
    ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hSsub : S ⊆ U := fun s hs => hSU s hs.1 hs.2
  have hha : AnalyticOnNhd ℂ (fun s => G s * F s + c s * deriv G s) U :=
    (hG.mul hF).add (hc.mul hG.deriv)
  have hzero := hha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ hnear
  have hp : (⟨(θ + 1) / 2, 0⟩ : ℂ) ∈ S :=
    ⟨show θ < (θ + 1) / 2 by linarith, show (θ + 1) / 2 < 1 by linarith⟩
  obtain ⟨z₁, hz₁, hGz₁⟩ : ∃ z ∈ S, G z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hev : G =ᶠ[nhds (⟨(θ + 1) / 2, 0⟩ : ℂ)] 0 :=
      Filter.eventually_of_mem (hSo.mem_nhds hp) fun z hz => hcon z hz
    exact hGz₀ (hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hSsub hp) hev hz₀)
  have hFc : AnalyticOnNhd ℂ (fun s => F s / c s) S := fun s hs =>
    (hF s (hSsub hs)).div (hc s (hSsub hs)) (hcS s hs.1 hs.2)
  have hEq : ∀ s ∈ S, G s * (F s / c s) = -deriv G s := by
    intro s hs
    have h0 : G s * F s + c s * deriv G s = 0 := by simpa using hzero (hSsub hs)
    rw [← mul_div_assoc, div_eq_iff (hcS s hs.1 hs.2)]
    linear_combination h0
  exact fun s h1 h2 => CleanRH.VortexGRHCoreV1.zero_free_of_mul_eq_neg_deriv hSo hSc
    (fun z hz => hG z (hSsub hz)) hFc hz₁ hGz₁ hEq s ⟨h1, h2⟩

/-- **Non-principal VRDP mode.** A power bound `O(n^θ)` on `B_χ(n) = ∑_{k ≤ n} χ(k) b(k)`
forces `L(s, χ) ≠ 0` for `Re s > θ`. -/
theorem mode_zero_free (χ : DirichletCharacter ℂ 9) (hχ : χ ≠ 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k * b k) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    ∀ s : ℂ, θ < s.re → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro s hs
  by_cases h1 : 1 ≤ s.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1
  push Not at h1
  have hUo : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected {z : ℂ | θ < z.re} := (convex_halfSpace_re_gt θ).isPreconnected
  have hGd := DirichletCharacter.differentiable_LFunction hχ
  have hGa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | θ < z.re} :=
    fun z _ => (hGd.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
  have hFd : DifferentiableOn ℂ (CleanRH.VortexGRHV1.F fun n : ℕ => χ n * b n) {z : ℂ | θ < z.re} :=
    fun z hz => (CleanRH.VortexGRHV1.F_differentiableAt _ hθ hO hz).differentiableWithinAt
  have hFa := hFd.analyticOnNhd hUo
  have hca : AnalyticOnNhd ℂ (fun z : ℂ => 1 - 2 * χ 2 / 2 ^ z) {z : ℂ | θ < z.re} :=
    fun z _ => ((factor_differentiable _).differentiableOn.analyticOnNhd isOpen_univ) z trivial
  have hre1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hmem : (2 + θ : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp; linarith
  have hmemU : (2 + θ : ℂ) ∈ {z : ℂ | θ < z.re} := by simp
  refine strip_zero_free hUo hUc (hs.trans h1) (fun z hz _ => hz) hGa hFa hca
    (fun z _ hz => factor_ne_zero (norm_chi_two χ) hz.ne) hmemU
    (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (le_of_lt hmem)) ?_ s hs h1
  filter_upwards [hre1.mem_nhds hmem] with z hz
  have hz' : 1 < z.re := hz
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds z] LSeries ↗χ :=
    Filter.eventually_of_mem (hre1.mem_nhds hz) fun w hw => DirichletCharacter.LFunction_eq_LSeries χ hw
  have hGz : DirichletCharacter.LFunction χ z ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz'.le
  rw [Pi.zero_apply, CleanRH.VortexGRHV1.F_eq_LSeries _ hθ hO (by linarith) (summable_twist_b χ hz'),
    LSeries_twist_b χ hz', hev.deriv_eq, ← DirichletCharacter.LFunction_eq_LSeries χ hz']
  have hcancel : DirichletCharacter.LFunction χ z * (-deriv (LSeries ↗χ) z /
      DirichletCharacter.LFunction χ z) = -deriv (LSeries ↗χ) z := by field_simp
  linear_combination (1 - 2 * χ 2 / 2 ^ z) * hcancel

/-- The half-plane `Re s > θ` minus the pole `s = 1` is preconnected (`θ < 1`). -/
lemma halfplane_minus_one {θ : ℝ} (hθ1 : θ < 1) : IsPreconnected ({z : ℂ | θ < z.re} \ {1}) := by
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
  have m3' : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
    Or.inl m3
  have hABC := hAB.union _ m3' m4 hC
  have m5' : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ ({z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im}) ∪
      {z : ℂ | θ < z.re} ∩ {z | z.im < 0} := Or.inl (Or.inr m5)
  have hABCD := hABC.union' ⟨_, m5', m6⟩ hD
  convert hABCD using 1
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union,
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

/-- The multiples of 3 contribute `T3(n) − 2·T3(n/2)` to the full defect sum. -/
lemma three_part (n : ℕ) :
    ∑ k ∈ Icc 1 n, (if 3 ∣ k then b k else 0) = (T3 n : ℂ) - 2 * (T3 (n / 2) : ℂ) := by
  have h2 : ∑ k ∈ Icc 1 n, (if 3 ∣ k then (if 2 ∣ k then (Λ (k / 2) : ℂ) else 0) else 0) =
      ∑ k ∈ Icc 1 n, (if 2 ∣ k then (if 3 ∣ k / 2 then (Λ (k / 2) : ℂ) else 0) else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 2 ∣ k
    · obtain ⟨j, rfl⟩ := hk
      have hj : 2 * j / 2 = j := by omega
      have h3 : 3 ∣ 2 * j ↔ 3 ∣ j := by omega
      simp only [hj, dvd_mul_right, if_true, h3]
    · simp [hk]
  have hsplit : ∑ k ∈ Icc 1 n, (if 3 ∣ k then b k else 0) =
      ∑ k ∈ Icc 1 n, (if 3 ∣ k then (Λ k : ℂ) else 0) - 2 * ∑ k ∈ Icc 1 n,
        (if 3 ∣ k then (if 2 ∣ k then (Λ (k / 2) : ℂ) else 0) else 0) := by
    simp only [b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hsplit, h2, dil_sum (fun j => if 3 ∣ j then (Λ j : ℂ) else 0)]
  simp only [T3, Complex.ofReal_sum, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero]

/-- **Principal VRDP mode (ζ).** A power bound on the principal mode mod 9 forces ζ to be
zero-free on `Re s > θ`. The dilation factor `1 − 2^{1−s}` cancels the pole at `s = 1`. -/
theorem zeta_zero_free_of_mode {θ : ℝ} (hθ : 0 < θ)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : DirichletCharacter ℂ 9) k * b k) =O[atTop]
      fun n ↦ (n : ℝ) ^ θ) :
    ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0 := by
  -- full defect sum
  have hdec : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, b k) = fun n : ℕ ↦
      (∑ k ∈ Icc 1 n, (1 : DirichletCharacter ℂ 9) (k : ZMod 9) * b k) + ((T3 n : ℂ) - 2 * (T3 (n / 2) : ℂ)) := by
    funext n
    rw [← three_part, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h3 : 3 ∣ k
    · have : ¬ IsUnit (k : ZMod 9) := fun hu => (isUnit_iff_not_three_dvd k).1 hu h3
      simp [MulChar.map_nonunit _ this, h3]
    · have hu : IsUnit (k : ZMod 9) := (isUnit_iff_not_three_dvd k).2 h3
      simp [MulChar.one_apply hu, h3]
  have hlog : (fun n : ℕ ↦ Real.log n) =O[atTop] fun n ↦ (n : ℝ) ^ θ :=
    ((isLittleO_log_rpow_atTop hθ).isBigO).comp_tendsto tendsto_natCast_atTop_atTop
  have hT : (fun n : ℕ ↦ (T3 n : ℂ) - 2 * (T3 (n / 2) : ℂ)) =O[atTop] fun n ↦ (n : ℝ) ^ θ := by
    refine IsBigO.trans ?_ hlog
    refine IsBigO.of_bound 3 (Eventually.of_forall fun n => ?_)
    have hmono : Real.log ((n / 2 : ℕ) : ℝ) ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos (n / 2) with h | h
      · rw [h]; simp [Real.log_natCast_nonneg]
      · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.div_le_self n 2)
    have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have e : (T3 n : ℂ) - 2 * (T3 (n / 2) : ℂ) = ((T3 n - 2 * T3 (n / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogn]
    have a1 := T3_nonneg n; have a2 := T3_nonneg (n / 2)
    have b1 := T3_le_log n; have b2 := T3_le_log (n / 2)
    rw [abs_le]; constructor <;> linarith
  have hfull : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, b k) =O[atTop] fun n ↦ (n : ℝ) ^ θ := by
    rw [hdec]; exact hO.add hT
  -- analytic transfer
  intro s hs
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  push Not at h1
  have hθ1 : θ < 1 := hs.trans h1
  set U : Set ℂ := {z | θ < z.re} \ {1} with hU
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  have hGd : DifferentiableOn ℂ riemannZeta U :=
    fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hGa := hGd.analyticOnNhd hUo
  have hFd : DifferentiableOn ℂ (CleanRH.VortexGRHV1.F b) U :=
    fun z hz => (CleanRH.VortexGRHV1.F_differentiableAt b hθ.le hfull hz.1).differentiableWithinAt
  have hFa := hFd.analyticOnNhd hUo
  have hca : AnalyticOnNhd ℂ (fun z : ℂ => (1 : ℂ) - 2 * (1 : ℂ) / (2 : ℂ) ^ z) U :=
    fun z _ => ((factor_differentiable 1).differentiableOn.analyticOnNhd isOpen_univ) z trivial
  have hre1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hmem : (2 + θ : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp; linarith
  have hmemU : (2 + θ : ℂ) ∈ U := ⟨by simp, fun e => by
    have := congrArg Complex.re e; simp at this; linarith⟩
  refine strip_zero_free hUo (halfplane_minus_one hθ1) hθ1
    (fun z hz hz1 => ⟨hz, fun e => by rw [e] at hz1; simp at hz1⟩) hGa hFa hca
    (fun z _ hz => factor_ne_zero (by simp) hz.ne) hmemU
    (riemannZeta_ne_zero_of_one_lt_re hmem) ?_ s hs h1
  filter_upwards [hre1.mem_nhds hmem] with z hz
  have hz' : 1 < z.re := hz
  have hGz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz'
  rw [Pi.zero_apply, CleanRH.VortexGRHV1.F_eq_LSeries b hθ.le hfull (by linarith) (summable_b hz'),
    LSeries_b hz']
  have hcancel : riemannZeta z * (-deriv riemannZeta z / riemannZeta z) = -deriv riemannZeta z := by
    field_simp
  linear_combination (1 - 2 * 1 / 2 ^ z) * hcancel

/-- **VRDP obstruction theorem.** If all six vortex class sums of the dilation defect are
`O(n^θ)` (`0 < θ`), then ζ and every L-function mod 9 are zero-free on `Re s > θ`.
So any unconditional power saving `θ < 1` for VRDP would be a zero-free strip. -/
theorem vrdp_obstruction {θ : ℝ} (hθ : 0 < θ)
    (hD : ∀ a : (ZMod 9)ˣ, (fun n : ℕ ↦ classSum b n a) =O[atTop] fun n ↦ (n : ℝ) ^ θ) :
    (∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) ∧
    ∀ χ : DirichletCharacter ℂ 9, χ ≠ 1 → ∀ s : ℂ, θ < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 := by
  have hmode : ∀ χ : DirichletCharacter ℂ 9,
      (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k * b k) =O[atTop] fun n ↦ (n : ℝ) ^ θ := by
    intro χ
    have : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k * b k) =
        fun n ↦ ∑ a : (ZMod 9)ˣ, χ a * classSum b n a := funext (mode_eq χ b)
    rw [this]
    exact IsBigO.fun_sum fun a _ => (hD a).const_mul_left (χ a)
  exact ⟨zeta_zero_free_of_mode hθ (hmode 1), fun χ hχ => mode_zero_free χ hχ hθ.le (hmode χ)⟩

end VortexIdeas.VortexDilationV1

#print axioms VortexIdeas.VortexDilationV1.classSum_dil
#print axioms VortexIdeas.VortexDilationV1.parseval
#print axioms VortexIdeas.VortexDilationV1.LSeries_twist_b
#print axioms VortexIdeas.VortexDilationV1.factor_ne_zero
#print axioms VortexIdeas.VortexDilationV1.vrdp_obstruction
