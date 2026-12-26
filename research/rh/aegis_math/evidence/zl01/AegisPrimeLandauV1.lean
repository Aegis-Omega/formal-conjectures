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

import AegisZetaLandauV1

/-!
# AEGIS Ω: any one-sided bound on ψ or θ gives a zero-free half-plane

Conditional criteria, Mathlib + AEGIS only (no Alpöge input, no Weil form,
no twist selection, no smoothing). For `1/2 < β < 1` each of

* `σ (ψ(x) − x) ≤ C x^β` with `σ = ±1` (so `ψ(x) − x ≤ C x^β`, or `x − ψ(x) ≤ C x^β`),
* `θ(x) − x ≤ C x^β`,
* `x − θ(x) ≤ C x^β`,

for all large real `x`, implies `ζ(s) ≠ 0` for `Re s > β`.

The signed ψ case repeats the argument of `AegisZetaLandauV1` with the
nonnegative sequence `b n = C n^β − σ (ψ(n) − n)` and the continuation
`C ζ(z−β) + σ (E(z−1) + (1 + R(z−1))/(z−1) + P′(z−1)/((z−1) P(z−1)))`.
The θ cases reduce to it: `θ ≤ ψ` and `ψ − θ ≤ C √x` (Mathlib
`Chebyshev.theta_le_psi`, `Chebyshev.psi_sub_theta_le_mul_sqrt`), with `√x ≤ x^β`.

The bounds themselves are not proved here.
-/

namespace AegisOmega.ZetaLandau.Signed
open Complex Filter Topology Finset
open scoped ComplexOrder
open AegisOmega.Discrete AegisOmega.ZetaLandau
noncomputable section

/-- Enlarging the constant on the initial segment. -/
lemma uniform_bound {σ β : ℝ} (hσ : |σ| ≤ 1) (hβ : 0 < β)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, σ * (Chebyshev.psi x - x) ≤ C * x ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, σ * (pref lam n - n) ≤ C * (n:ℝ)^β := by
  obtain ⟨C, hC⟩ := hψ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hC)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hpN := pref_nonneg N
  refine ⟨max C 0 + (pref lam N + N), by positivity, fun n => ?_⟩
  have hp : 0 ≤ (n:ℝ)^β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have habs : σ * (pref lam n - n) ≤ pref lam n + n := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    calc σ * (pref lam n - n) ≤ |σ * (pref lam n - n)| := le_abs_self _
      _ = |σ| * |pref lam n - n| := abs_mul _ _
      _ ≤ 1 * (pref lam n + n) := mul_le_mul hσ (by
          rw [abs_le]; constructor <;> linarith [pref_nonneg n]) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [prefix_zero, Real.zero_rpow hβ.ne']
  rcases le_or_gt N n with hNn | hNn
  · have h := hN n hNn
    rw [psi_nat] at h
    calc σ * (pref lam n - n) ≤ C * (n:ℝ)^β := h
      _ ≤ max C 0 * (n:ℝ)^β := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ _ := by nlinarith
  · have h1 : (1:ℝ) ≤ (n:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hpos) hβ.le
    have h2 : (n:ℝ) ≤ N := by exact_mod_cast hNn.le
    have h3 := pref_mono hNn.le
    nlinarith [le_max_right C 0]

/-- `b n = C n^β + σ n − σ ψ(n)`. -/
def b (C σ β : ℝ) (n : ℕ) : ℝ := C * pw β n + σ * pw 1 n - σ * pref lam n

lemma embed_b (C σ β : ℝ) :
    embed (b C σ β) =
      (C:ℂ) • embed (pw β) + (σ:ℂ) • embed (pw 1) - (σ:ℂ) • embed (pref lam) := by
  funext n; simp [embed, b]

lemma b_nonneg {C σ β : ℝ} (h : ∀ n : ℕ, σ * (pref lam n - n) ≤ C * (n:ℝ)^β) (n : ℕ) :
    0 ≤ b C σ β n := by
  have := h n; simp only [b, pw, Real.rpow_one]; linarith

lemma b_abscissa {C σ β : ℝ} (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (hβ1 : β ≤ 1)
    (h : ∀ n : ℕ, σ * (pref lam n - n) ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b C σ β)) ≤ ((2:ℝ) : EReal) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
    ⟨C + 1 + (Real.log 4 + 4), fun n hn => ?_⟩
  rw [embed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b_nonneg h n), Real.rpow_one]
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : (n:ℝ)^β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1
  have hψ : pref lam n ≤ (Real.log 4 + 4) * n := by
    rw [← psi_nat]; exact Chebyshev.psi_le_const_mul_self hn0
  have hs : σ * n - σ * pref lam n ≤ n + (Real.log 4 + 4) * n := by
    calc σ * n - σ * pref lam n = σ * (n - pref lam n) := by ring
      _ ≤ |σ * (n - pref lam n)| := le_abs_self _
      _ = |σ| * |n - pref lam n| := abs_mul _ _
      _ ≤ 1 * (n + (Real.log 4 + 4) * n) := mul_le_mul hσ (by
          rw [abs_le]; constructor <;> nlinarith [pref_nonneg n]) (abs_nonneg _) (by positivity)
      _ = _ := one_mul _
  simp only [b, pw, Real.rpow_one]
  nlinarith

/-- The `σ`-part of the continuation. -/
def G (z : ℂ) : ℂ := E (z - 1) + (1 + R (z - 1)) / (z - 1) + B (z - 1)

def H (C σ β : ℝ) (z : ℂ) : ℂ := C * riemannZeta (z - β) + σ * G z

lemma G_analytic {β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re)
    (hP : P (z - 1) ≠ 0) : AnalyticAt ℂ G z := by
  have h2 : z - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hR : AnalyticAt ℂ (fun z : ℂ => R (z - 1)) z :=
    comp_sub (R_analytic (show 1/2 < (z-1).re by simp; linarith))
  have hE : AnalyticAt ℂ (fun z : ℂ => E (z - 1)) z := comp_sub (E_differentiable.analyticAt _)
  have hB : AnalyticAt ℂ (fun z : ℂ => B (z - 1)) z := comp_sub (B_analytic h2 hP)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact (hE.add ((analyticAt_const.add hR).div hl h2)).add hB

lemma G_mero {β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re) : MeromorphicAt G z := by
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  have hR : AnalyticAt ℂ (fun z : ℂ => R (z - 1)) z :=
    comp_sub (R_analytic (show 1/2 < (z-1).re by simp; linarith))
  have hE : AnalyticAt ℂ (fun z : ℂ => E (z - 1)) z := comp_sub (E_differentiable.analyticAt _)
  have hB : MeromorphicAt (fun z : ℂ => B (z - 1)) z :=
    MeromorphicAt.comp_analyticAt (g := fun w : ℂ => w - 1) (B_mero (z - 1)) hl
  exact (hE.meromorphicAt.add
    ((analyticAt_const.add hR).meromorphicAt.div hl.meromorphicAt)).add hB

lemma zeta_shift_analytic {β : ℝ} {z : ℂ} (hz : β + 1 < z.re) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - β)) z := by
  have h1 : z - β ≠ 1 := by
    intro e; have := congrArg re e; simp at this; linarith
  exact comp_sub (zeta_analytic h1)

lemma H_analytic {C σ β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re)
    (hP : P (z - 1) ≠ 0) : AnalyticAt ℂ (H C σ β) z :=
  (analyticAt_const.mul (zeta_shift_analytic hz)).add
    (analyticAt_const.mul (G_analytic hβ hz hP))

lemma H_mero {C σ β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re) :
    MeromorphicAt (H C σ β) z :=
  (analyticAt_const.mul (zeta_shift_analytic hz)).meromorphicAt.add
    (analyticAt_const.meromorphicAt.mul (G_mero hβ hz))

lemma H_eq_far {C σ β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1) {z : ℂ} (hz : 5 < z.re) :
    LSeries (embed (b C σ β)) z = H C σ β z := by
  set s := z - 1 with hsdef
  have hzs : z = s + 1 := by rw [hsdef]; ring
  have hs4 : 4 < s.re := by simp [s]; linarith
  have hs1 : s ≠ 1 := by intro e; rw [e] at hs4; norm_num at hs4
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs4; norm_num at hs4
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hsum1 : LSeriesSummable (embed (pw β)) z := pw_summable (by linarith)
  have hsum2 : LSeriesSummable (embed (pw 1)) z := pw_summable (by linarith)
  have hsum3 : LSeriesSummable (embed (pref lam)) z :=
    lam_moderate.next.sum (by simp; linarith)
  rw [embed_b, LSeries_sub ((hsum1.smul _).add (hsum2.smul _)) (hsum3.smul _),
    LSeries_add (hsum1.smul _) (hsum2.smul _), LSeries_smul, LSeries_smul, LSeries_smul,
    pw_series (by linarith), pw_series (by linarith)]
  have hpsi := psi_series hs4
  rw [lam_series (by linarith), ← hzs] at hpsi
  have hL : LSeries (embed (pref lam)) z = (- deriv riemannZeta s / riemannZeta s - R s) / s := by
    rw [eq_div_iff hs0]; linear_combination -hpsi
  rw [hL, H, G, B, ← hsdef, E_of_ne hs1, deriv_P_of_ne hs1, P_of_ne hs1]
  have hz1 : z - (1:ℝ) = s := by push_cast; rfl
  rw [hz1]
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

lemma H_eq_punctured {C σ β c : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1) (hc : β + 1 ≤ c)
    (hL : LSeries.abscissaOfAbsConv (embed (b C σ β)) ≤ (c : EReal))
    {w : ℂ} (hw : c < w.re) :
    H C σ β =ᶠ[𝓝[≠] w] LSeries (embed (b C σ β)) := by
  let U := {z : ℂ | c < z.re}
  have hU : IsPreconnected U := (convex_halfSpace_re_gt c).isPreconnected
  have hHm : MeromorphicOn (H C σ β) U := fun z hz => H_mero hβ (by
    change c < z.re at hz; linarith)
  have hLm : MeromorphicOn (LSeries (embed (b C σ β))) U := fun z hz =>
    (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) from
      hL.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).meromorphicAt
  let z₀ : ℂ := (max c 5 + 1 : ℝ)
  have hz₀ : z₀ ∈ U := by
    change c < (z₀).re; simp only [z₀, ofReal_re]; linarith [le_max_left c 5]
  have hfar : H C σ β =ᶠ[𝓝 z₀] LSeries (embed (b C σ β)) := by
    have ho : IsOpen {z : ℂ | 5 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 5 < z₀.re by
      simp only [z₀, ofReal_re]; linarith [le_max_right c 5])] with z hz
    exact (H_eq_far hβ hβ1 hz).symm
  exact meromorphic_path hU hHm hLm hz₀ hfar hw

theorem abscissa_le {C σ β : ℝ} (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (hβ : 1/2 < β) (hβ1 : β < 1)
    (h : ∀ n : ℕ, σ * (pref lam n - n) ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b C σ β)) ≤ ((β + 1 : ℝ) : EReal) := by
  have hb2 := b_abscissa hC hσ hβ1.le h
  have hg : 0 ≤ embed (b C σ β) := fun n => Complex.zero_le_real.mpr (b_nonneg h n)
  by_contra! hlt
  generalize e : LSeries.abscissaOfAbsConv (embed (b C σ β)) = r at hlt hb2
  cases r with
  | bot => exact not_lt_of_ge bot_le hlt
  | top => exact (EReal.coe_lt_top _).not_ge hb2
  | coe a =>
    have ha : β + 1 < a := EReal.coe_lt_coe_iff.mp hlt
    have ha2 : a ≤ 2 := EReal.coe_le_coe_iff.mp hb2
    have hP : P ((a:ℂ) - 1) ≠ 0 := by
      have := P_ne_zero_real (x := a - 1) (by linarith) (by linarith)
      simpa using this
    have han : AnalyticAt ℂ (H C σ β) (a:ℂ) := H_analytic hβ (by simpa using ha) hP
    apply landau hg e han
    filter_upwards [han.eventually_analyticAt] with z hz hza
    have hpunct := H_eq_punctured (c := a) hβ hβ1 ha.le e.le hza
    exact eq_of_punctured hpunct hz.continuousAt
      (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) by
        rw [e]; exact EReal.coe_lt_coe_iff.mpr hza)).continuousAt

/-- **Signed ψ criterion.** `σ (ψ(x) − x) ≤ C x^β` for large `x`, `σ = ±1`. -/
theorem riemannZeta_ne_zero_of_signed_psi_bound {σ β : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hβ : 1/2 < β) (hβ1 : β < 1)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, σ * (Chebyshev.psi x - x) ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  have hσa : |σ| ≤ 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : (σ:ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨C, hC, hb⟩ := uniform_bound hσa (by linarith) hψ
  have habs := abscissa_le hC hσa hβ hβ1 hb
  intro hz
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; simp at hρre; linarith
  have hPρ : P ρ = 0 := by rw [P_of_ne hρ1, hz, mul_zero]
  obtain ⟨n, hn, hres⟩ := logDeriv_residue hPρ
  set w := ρ + 1 with hw
  have hwre : β + 1 < w.re := by simp [w]; linarith
  have hpunct := H_eq_punctured (c := β + 1) hβ hβ1 le_rfl habs hwre
  have hw1 : w - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp [w] at this; linarith
  -- `B(z−1) = K z` near `w`, `K` continuous at `w`.
  let K : ℂ → ℂ := fun z =>
    (LSeries (embed (b C σ β)) z - C * riemannZeta (z - β)) / σ
      - E (z - 1) - (1 + R (z - 1)) / (z - 1)
  have hKc : ContinuousAt K w := by
    have hL := (LSeries_analyticOnNhd (embed (b C σ β)) w (show _ < ((w.re : ℝ) : EReal) from
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hwre))).continuousAt
    have hZ := (zeta_shift_analytic (β := β) hwre).continuousAt
    have hE := (comp_sub (c := 1) (E_differentiable.analyticAt (w - 1))).continuousAt
    have hR := (comp_sub (c := 1) (R_analytic (s := w - 1)
      (show 1/2 < (w-1).re by simp [w]; linarith))).continuousAt
    exact (((hL.sub (continuousAt_const.mul hZ)).div_const _).sub hE).sub
      ((continuousAt_const.add hR).div (continuousAt_id.sub continuousAt_const) hw1)
  have hBK : (fun z => B (z - 1)) =ᶠ[𝓝[≠] w] K := by
    filter_upwards [hpunct] with z hz
    simp only [K]
    rw [← hz, H, G]
    field_simp
    ring
  have hshift : Tendsto (fun y : ℂ => y + 1) (𝓝[≠] ρ) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun e => hy (add_right_cancel e)
  have hBlim : Tendsto B (𝓝[≠] ρ) (𝓝 (K w)) := by
    have h1 : Tendsto (fun z => B (z - 1)) (𝓝[≠] w) (𝓝 (K w)) :=
      (hKc.tendsto.mono_left nhdsWithin_le_nhds).congr' hBK.symm
    refine (h1.comp hshift).congr fun y => ?_
    simp
  have hzero : Tendsto (fun y => (y - ρ) * B y) (𝓝[≠] ρ) (𝓝 0) := by
    have hsub : Tendsto (fun y : ℂ => y - ρ) (𝓝[≠] ρ) (𝓝 0) := by
      have h : Tendsto (fun y : ℂ => y - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) :=
        (continuous_id.sub continuous_const).tendsto ρ
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    simpa using hsub.mul hBlim
  have hother : Tendsto (fun y => (y - ρ) * B y) (𝓝[≠] ρ) (𝓝 ((n:ℂ) / ρ)) := by
    have hy : Tendsto (fun y : ℂ => y) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    refine (hres.div hy hρ0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy'
    show (y - ρ) * deriv P y / P y / y = (y - ρ) * B y
    simp only [B]
    by_cases hy0 : y = 0
    · simp [hy0]
    by_cases hP0 : P y = 0
    · simp [hP0]
    field_simp
  have heq := tendsto_nhds_unique hother hzero
  have : (n:ℂ) = 0 := by
    have := congrArg (· * ρ) heq
    simpa [hρ0] using this
  have : n = 0 := by exact_mod_cast this
  omega

/-- Lower bound `x − ψ(x) ≤ C x^β`. -/
theorem riemannZeta_ne_zero_of_psi_lower {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, x - Chebyshev.psi x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_signed_psi_bound (σ := -1) (.inr rfl) hβ hβ1 ?_ hρre
  obtain ⟨C, hC⟩ := hψ
  exact ⟨C, hC.mono fun x hx => by linarith⟩

/-- Lower bound `x − θ(x) ≤ C x^β` (since `θ ≤ ψ`). -/
theorem riemannZeta_ne_zero_of_theta_lower {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hθ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, x - Chebyshev.theta x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_psi_lower hβ hβ1 ?_ hρre
  obtain ⟨C, hC⟩ := hθ
  exact ⟨C, hC.mono fun x hx => by linarith [Chebyshev.theta_le_psi x]⟩

/-- Upper bound `θ(x) − x ≤ C x^β` (since `ψ − θ ≤ C' √x` and `√x ≤ x^β`). -/
theorem riemannZeta_ne_zero_of_theta_upper {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hθ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Chebyshev.theta x - x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_psi_bound hβ hβ1 ?_ hρre
  obtain ⟨C, hC⟩ := hθ
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨C + max D 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hsq : Real.sqrt x ≤ x ^ β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hβ.le
  have hpos : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h1 : D * Real.sqrt x ≤ max D 0 * x ^ β :=
    (mul_le_mul_of_nonneg_right (le_max_left D 0) hpos).trans
      (mul_le_mul_of_nonneg_left hsq (le_max_right D 0))
  have h2 := hD x
  nlinarith

end
end AegisOmega.ZetaLandau.Signed

#print axioms AegisOmega.ZetaLandau.Signed.riemannZeta_ne_zero_of_signed_psi_bound
#print axioms AegisOmega.ZetaLandau.Signed.riemannZeta_ne_zero_of_psi_lower
#print axioms AegisOmega.ZetaLandau.Signed.riemannZeta_ne_zero_of_theta_lower
#print axioms AegisOmega.ZetaLandau.Signed.riemannZeta_ne_zero_of_theta_upper
