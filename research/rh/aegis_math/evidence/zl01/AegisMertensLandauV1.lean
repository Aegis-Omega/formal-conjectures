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
# AEGIS Ω: a one-sided bound on the Mertens function gives a zero-free half-plane

Conditional criterion, Mathlib + AEGIS only (no Alpöge input, no Weil form,
no twist selection, no smoothing):

  if `σ · M(x) ≤ C·x^β` for all large real `x`, with `σ = ±1` and `1/2 < β < 1`,
  then `ζ(s) ≠ 0` for `Re s > β`.

Here `M(x) = Σ_{k ≤ x} μ(k)`. Either sign suffices.

Same bridge as `AegisZetaLandauV1`: the nonnegative sequence
`b n = C n^β − σ M(n)` and the exact discrete Abel summation `step`:
`L(μ, s) = s · L(M, s+1) + R(s)`. With `L(μ, s) = 1/ζ(s)` (Mathlib) and
`Q(s) = (s−1)/P(s)`, `P = (s−1)ζ` entire, the continuation is
`C ζ(z−β) − σ (Q(z−1) − R(z−1))/(z−1)`. `1/ζ` has no pole at `s = 1`.
Its real singularities on `(β, 1)` would be real zeros of ζ; `ZetaRealNegV1`
excludes them. A zero ρ with `Re ρ > β` forces `Q · P → 0`, against `Q · P = s − 1`.

The bound on `M` is not proved here.
-/

namespace AegisOmega.ZetaLandau.Mertens
open Complex Filter Topology Finset
open scoped ComplexOrder LSeries.notation
open AegisOmega.Discrete AegisOmega.ZetaLandau
noncomputable section

/-- The Mertens function, `Σ_{0 < k ≤ x} μ(k)`. -/
def mertens (x : ℝ) : ℝ := ∑ k ∈ Ioc 0 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ)

def mob (n : ℕ) : ℝ := (ArithmeticFunction.moebius n : ℝ)

lemma mob_zero : mob 0 = 0 := by simp [mob]

lemma abs_mob (n : ℕ) : |mob n| ≤ 1 := by
  have := ArithmeticFunction.abs_moebius_le_one (n := n)
  simp only [mob]; exact_mod_cast this

lemma mob_moderate : Moderate 0 mob := by
  refine ⟨1, by norm_num, fun n hn => ?_⟩
  have h1 : (1:ℝ) ≤ (n:ℝ)^((((0:ℕ):ℝ)) + 1/4) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  linarith [abs_mob n]

lemma mertens_nat (n : ℕ) : mertens n = pref mob n := by
  simp [mertens, pref, mob]

lemma abs_pref_mob (n : ℕ) : |pref mob n| ≤ n := by
  unfold pref
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Ioc 0 n, |mob i| ≤ ∑ _i ∈ Ioc 0 n, (1:ℝ) := sum_le_sum fun i _ => abs_mob i
    _ = n := by simp

def RM : ℂ → ℂ := remainder 0 (pref mob)

lemma RM_analytic {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ RM s :=
  (remainder_diff (l := 0) (a := pref mob) mob_moderate.next).analyticAt
    (eta_open.mem_nhds (show s ∈ etaDomain from hs))

lemma mertens_series {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed mob) s = s * LSeries (embed (pref mob)) (s+1) + RM s := by
  have := step mob_moderate mob_zero hs
  simpa [RM] using this

lemma mob_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (embed mob) s = 1 / riemannZeta s := by
  have he : embed mob = ↗ArithmeticFunction.moebius := by
    funext n; simp [embed, mob]
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [he, eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)]
  linear_combination h

/-- `Q(s) = (s−1)/P(s)`, equal to `1/ζ(s)` for `s ≠ 1`. -/
def Q (s : ℂ) : ℂ := (s - 1) / P s

lemma Q_of_ne {s : ℂ} (hs : s ≠ 1) : Q s = 1 / riemannZeta s := by
  rw [Q, P_of_ne hs]
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  by_cases hz : riemannZeta s = 0
  · simp [hz]
  · field_simp

lemma Q_analytic {s : ℂ} (hP : P s ≠ 0) : AnalyticAt ℂ Q s :=
  (analyticAt_id.sub analyticAt_const).div (P_analytic s) hP

lemma Q_mero (s : ℂ) : MeromorphicAt Q s :=
  (analyticAt_id.sub analyticAt_const).meromorphicAt.div (P_analytic s).meromorphicAt

/-- Enlarging the constant on the initial segment. -/
lemma uniform_bound {σ β : ℝ} (hσ : |σ| ≤ 1) (hβ : 0 < β)
    (hM : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, σ * mertens x ≤ C * x ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, σ * pref mob n ≤ C * (n:ℝ)^β := by
  obtain ⟨C, hC⟩ := hM
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hC)
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨max C 0 + N, by positivity, fun n => ?_⟩
  have hp : 0 ≤ (n:ℝ)^β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hsm : σ * pref mob n ≤ n := by
    calc σ * pref mob n ≤ |σ * pref mob n| := le_abs_self _
      _ = |σ| * |pref mob n| := abs_mul _ _
      _ ≤ 1 * n := mul_le_mul hσ (abs_pref_mob n) (abs_nonneg _) (by norm_num)
      _ = n := one_mul _
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [prefix_zero, Real.zero_rpow hβ.ne']
  rcases le_or_gt N n with hNn | hNn
  · have h := hN n hNn
    rw [mertens_nat] at h
    calc σ * pref mob n ≤ C * (n:ℝ)^β := h
      _ ≤ max C 0 * (n:ℝ)^β := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ _ := by nlinarith
  · have h1 : (1:ℝ) ≤ (n:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hpos) hβ.le
    have h2 : (n:ℝ) ≤ N := by exact_mod_cast hNn.le
    nlinarith [le_max_right C 0]

/-- `b n = C n^β − σ M(n)`. -/
def b (C σ β : ℝ) (n : ℕ) : ℝ := C * pw β n - σ * pref mob n

lemma embed_b (C σ β : ℝ) :
    embed (b C σ β) = (C:ℂ) • embed (pw β) - (σ:ℂ) • embed (pref mob) := by
  funext n; simp [embed, b]

lemma b_nonneg {C σ β : ℝ} (h : ∀ n : ℕ, σ * pref mob n ≤ C * (n:ℝ)^β) (n : ℕ) :
    0 ≤ b C σ β n := by
  have := h n; simp only [b, pw]; linarith

lemma b_abscissa {C σ β : ℝ} (hC : 0 ≤ C) (hσ : |σ| ≤ 1) (hβ1 : β ≤ 1)
    (h : ∀ n : ℕ, σ * pref mob n ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b C σ β)) ≤ ((2:ℝ) : EReal) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C + 1, fun n hn => ?_⟩
  rw [embed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b_nonneg h n), Real.rpow_one]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : (n:ℝ)^β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1
  have hs : -(σ * pref mob n) ≤ n := by
    calc -(σ * pref mob n) ≤ |σ * pref mob n| := neg_le_abs _
      _ = |σ| * |pref mob n| := abs_mul _ _
      _ ≤ 1 * n := mul_le_mul hσ (abs_pref_mob n) (abs_nonneg _) (by norm_num)
      _ = n := one_mul _
  simp only [b, pw]
  nlinarith

/-- The continuation. -/
def H (C σ β : ℝ) (z : ℂ) : ℂ :=
  C * riemannZeta (z - β) - σ * (Q (z - 1) - RM (z - 1)) / (z - 1)

lemma H_analytic {C σ β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re)
    (hP : P (z - 1) ≠ 0) : AnalyticAt ℂ (H C σ β) z := by
  have h1 : z - β ≠ 1 := by
    intro e; have := congrArg re e; simp at this; linarith
  have h2 : z - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hR : AnalyticAt ℂ (fun z : ℂ => RM (z - 1)) z :=
    comp_sub (RM_analytic (show 1/2 < (z-1).re by simp; linarith))
  have hZ : AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - β)) z := comp_sub (zeta_analytic h1)
  have hQ : AnalyticAt ℂ (fun z : ℂ => Q (z - 1)) z := comp_sub (Q_analytic hP)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact (analyticAt_const.mul hZ).sub ((analyticAt_const.mul (hQ.sub hR)).div hl h2)

lemma H_mero {C σ β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re) :
    MeromorphicAt (H C σ β) z := by
  have h1 : z - β ≠ 1 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  have hR : AnalyticAt ℂ (fun z : ℂ => RM (z - 1)) z :=
    comp_sub (RM_analytic (show 1/2 < (z-1).re by simp; linarith))
  have hZ : AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - β)) z := comp_sub (zeta_analytic h1)
  have hQ : MeromorphicAt (fun z : ℂ => Q (z - 1)) z :=
    MeromorphicAt.comp_analyticAt (g := fun w : ℂ => w - 1) (Q_mero (z - 1)) hl
  exact (analyticAt_const.mul hZ).meromorphicAt.sub
    ((analyticAt_const.meromorphicAt.mul (hQ.sub hR.meromorphicAt)).div hl.meromorphicAt)

lemma H_eq_far {C σ β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1) {z : ℂ} (hz : 5 < z.re) :
    LSeries (embed (b C σ β)) z = H C σ β z := by
  set s := z - 1 with hsdef
  have hzs : z = s + 1 := by rw [hsdef]; ring
  have hs4 : 4 < s.re := by simp [s]; linarith
  have hs1 : s ≠ 1 := by intro e; rw [e] at hs4; norm_num at hs4
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs4; norm_num at hs4
  have hsum1 : LSeriesSummable (embed (pw β)) z := pw_summable (by linarith)
  have hsum3 : LSeriesSummable (embed (pref mob)) z :=
    mob_moderate.next.sum (by simp; linarith)
  rw [embed_b, LSeries_sub (hsum1.smul _) (hsum3.smul _), LSeries_smul, LSeries_smul,
    pw_series (by linarith)]
  have hm := mertens_series hs4
  rw [mob_series (by linarith), ← hzs] at hm
  have hL : LSeries (embed (pref mob)) z = (1 / riemannZeta s - RM s) / s := by
    rw [eq_div_iff hs0]; linear_combination -hm
  rw [hL, H, ← hsdef, Q_of_ne hs1]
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
    (h : ∀ n : ℕ, σ * pref mob n ≤ C * (n:ℝ)^β) :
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

/-- **Conditional criterion (Mertens, either sign).** -/
theorem riemannZeta_ne_zero_of_mertens_bound {σ β : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hβ : 1/2 < β) (hβ1 : β < 1)
    (hM : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, σ * mertens x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  have hσa : |σ| ≤ 1 := by rcases hσ with h | h <;> simp [h]
  have hσ0 : (σ:ℂ) ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨C, hC, hb⟩ := uniform_bound hσa (by linarith) hM
  have habs := abscissa_le hC hσa hβ hβ1 hb
  intro hz
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  have hPρ : P ρ = 0 := by rw [P_of_ne hρ1, hz, mul_zero]
  set w := ρ + 1 with hw
  have hwre : β + 1 < w.re := by simp [w]; linarith
  have hpunct := H_eq_punctured (c := β + 1) hβ hβ1 le_rfl habs hwre
  have hw1 : w - β ≠ 1 := by
    intro e; have := congrArg re e; simp [w] at this; linarith
  -- `Q(z−1) = K z` on a punctured neighbourhood of `w`, with `K` continuous at `w`.
  let K : ℂ → ℂ := fun z =>
    RM (z - 1) - (LSeries (embed (b C σ β)) z - C * riemannZeta (z - β)) * (z - 1) / σ
  have hKc : ContinuousAt K w := by
    have hL := (LSeries_analyticOnNhd (embed (b C σ β)) w (show _ < ((w.re : ℝ) : EReal) from
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hwre))).continuousAt
    have hR := (comp_sub (c := 1) (RM_analytic (s := w - 1)
      (show 1/2 < (w-1).re by simp [w]; linarith))).continuousAt
    have hZ := (comp_sub (c := (β:ℂ)) (zeta_analytic hw1)).continuousAt
    exact hR.sub (((hL.sub (continuousAt_const.mul hZ)).mul
      (continuousAt_id.sub continuousAt_const)).div_const _)
  have hQK : (fun z => Q (z - 1)) =ᶠ[𝓝[≠] w] K := by
    have hne : ∀ᶠ z in 𝓝[≠] w, z - 1 ≠ 0 := by
      have : ∀ᶠ z in 𝓝 w, z - 1 ≠ 0 :=
        ((continuous_id.sub continuous_const).continuousAt (x := w)).eventually_ne
          (by intro e; have := congrArg re e; simp [w] at this; linarith)
      exact nhdsWithin_le_nhds this
    filter_upwards [hpunct, hne] with z hz hz1
    simp only [K]
    rw [← hz, H]
    field_simp
    ring
  have hshift : Tendsto (fun y : ℂ => y + 1) (𝓝[≠] ρ) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun e => hy (add_right_cancel e)
  have hQlim : Tendsto Q (𝓝[≠] ρ) (𝓝 (K w)) := by
    have h1 : Tendsto (fun z => Q (z - 1)) (𝓝[≠] w) (𝓝 (K w)) :=
      (hKc.tendsto.mono_left nhdsWithin_le_nhds).congr' hQK.symm
    refine (h1.comp hshift).congr fun y => ?_
    simp
  have hPlim : Tendsto P (𝓝[≠] ρ) (𝓝 0) := by
    rw [← hPρ]; exact (P_analytic ρ).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun y => Q y * P y) (𝓝[≠] ρ) (𝓝 0) := by
    simpa using hQlim.mul hPlim
  have hPne : ∀ᶠ y in 𝓝[≠] ρ, P y ≠ 0 :=
    ((P_analytic ρ).eventually_eq_zero_or_eventually_ne_zero).resolve_left
      (P_not_locally_zero ρ)
  have hone : Tendsto (fun y => Q y * P y) (𝓝[≠] ρ) (𝓝 (ρ - 1)) := by
    have h : Tendsto (fun y : ℂ => y - 1) (𝓝[≠] ρ) (𝓝 (ρ - 1)) :=
      ((continuous_id.sub continuous_const).tendsto ρ).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [hPne] with y hy
    simp only [Q]; field_simp
  have := tendsto_nhds_unique hone hzero
  exact hρ1 (sub_eq_zero.mp this)

/-- Upper bound `M(x) ≤ C x^β`. -/
theorem riemannZeta_ne_zero_of_mertens_le {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hM : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, mertens x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 :=
  riemannZeta_ne_zero_of_mertens_bound (σ := 1) (.inl rfl) hβ hβ1
    (by simpa using hM) hρre

/-- Lower bound `−C x^β ≤ M(x)`. -/
theorem riemannZeta_ne_zero_of_le_mertens {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hM : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, -(C * x ^ β) ≤ mertens x)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  refine riemannZeta_ne_zero_of_mertens_bound (σ := -1) (.inr rfl) hβ hβ1 ?_ hρre
  obtain ⟨C, hC⟩ := hM
  exact ⟨C, hC.mono fun x hx => by linarith⟩

end
end AegisOmega.ZetaLandau.Mertens

#print axioms AegisOmega.ZetaLandau.Mertens.riemannZeta_ne_zero_of_mertens_bound
#print axioms AegisOmega.ZetaLandau.Mertens.riemannZeta_ne_zero_of_mertens_le
#print axioms AegisOmega.ZetaLandau.Mertens.riemannZeta_ne_zero_of_le_mertens
