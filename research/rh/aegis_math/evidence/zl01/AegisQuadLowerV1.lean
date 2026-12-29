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
import AegisQuadBridgeStmtV1

/-!
# AEGIS Ω: proof of `QuadLowerBridge`

For a quadratic Dirichlet character `χ`, a lower bound `−C x^β ≤ ψ(x, χ)`
(`1/2 < β < 1`) implies that `L(s, χ)` has no zeros with `Re s > β`.
Real zeros are included, so a Siegel zero in `(β, 1)` is excluded too.

Bridge: `b n = C n^β + ψ(n, χ) ≥ 0` and the AEGIS discrete Abel step
`L(Λχ, s) = s · L(ψχ, s+1) + R(s)`, with `L(Λχ, s) = −L′/L(s, χ)` (Mathlib).
Let `a` be the abscissa of `L(b, ·)`.

* If `a ≤ β + 1`: a zero ρ with `Re ρ > β` gives `(y−ρ) L′/L(y) → m ≥ 1`
  but also `→ 0` (the series is holomorphic at `ρ + 1`).
* If `a > β + 1` and `L(a−1, χ) ≠ 0`: Landau's theorem (`landau`) is violated.
* If `a > β + 1` and `L(a−1, χ) = 0`: for real `t ↓ a`,
  `(t−a)(t−1) L(b, t) ≥ 0` while it tends to `−m < 0`. This is the sign step.

Same `landau`, `meromorphic_path`, `step` and `pw` as ZL-01; no Alpöge
input, no Weil form, no twist selection, no smoothing.
-/

namespace AegisOmega.QuadBridge
open Complex Filter Topology Finset
open scoped ComplexOrder
open AegisOmega.Discrete AegisOmega.ZetaLandau
noncomputable section

variable {N : ℕ} [NeZero N]

/-! ## Generic order-of-zero limit -/

lemma not_locally_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z₁ : ℂ} (h₁ : F z₁ ≠ 0)
    (ρ : ℂ) : ¬ ∀ᶠ z in 𝓝 ρ, F z = 0 := by
  intro h
  have hz := (show AnalyticOnNhd ℂ F Set.univ from fun z _ => hF.analyticAt z
    ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ ρ) h (Set.mem_univ z₁)
  exact h₁ hz

lemma residue {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z₁ : ℂ} (h₁ : F z₁ ≠ 0)
    {ρ : ℂ} (hρ : F ρ = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ Tendsto (fun y => (y - ρ) * deriv F y / F y) (𝓝[≠] ρ) (𝓝 (n:ℂ)) := by
  obtain ⟨n, h, han, hne, heq⟩ :=
    (hF.analyticAt ρ).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (not_locally_zero hF h₁ ρ)
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have := heq.self_of_nhds
      simp at this
      exact absurd (this.symm.trans hρ) hne
    · exact h0
  refine ⟨n, hn, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlim : Tendsto (fun y => (m+1:ℂ) + (y - ρ) * deriv h y / h y) (𝓝[≠] ρ)
      (𝓝 ((m+1:ℕ):ℂ)) := by
    have hc : ContinuousAt (fun y => (m+1:ℂ) + (y - ρ) * deriv h y / h y) ρ :=
      continuousAt_const.add (((continuousAt_id.sub continuousAt_const).mul
        han.deriv.continuousAt).div han.continuousAt hne)
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
    simpa using this
  refine hlim.congr' ?_
  have hev := heq.eventually_nhds
  filter_upwards [nhdsWithin_le_nhds (hev), nhdsWithin_le_nhds han.eventually_analyticAt,
    nhdsWithin_le_nhds (han.continuousAt.eventually_ne hne), self_mem_nhdsWithin]
    with y hy hya hyn hyρ
  have hyρ' : y - ρ ≠ 0 := sub_ne_zero.mpr hyρ
  have hy' : F =ᶠ[𝓝 y] fun x => (x - ρ)^(m+1) * h x := by
    filter_upwards [hy] with x hx; simpa [smul_eq_mul] using hx
  have hd : deriv F y = ((m+1:ℕ):ℂ) * (y - ρ)^m * h y + (y - ρ)^(m+1) * deriv h y := by
    rw [hy'.deriv_eq]
    have h1 : HasDerivAt (fun x => (x - ρ)^(m+1) * h x)
        ((↑(m+1) * (y - ρ)^(m+1-1) * 1) * h y + (y - ρ)^(m+1) * deriv h y) y :=
      (((hasDerivAt_id' y).sub_const ρ).pow (m+1)).mul hya.differentiableAt.hasDerivAt
    rw [h1.deriv]
    simp only [Nat.add_sub_cancel, mul_one]
  have hP : F y = (y - ρ)^(m+1) * h y := hy'.self_of_nhds
  rw [hd, hP]
  push_cast
  field_simp
  ring

/-! ## The twisted von Mangoldt sequence -/

/-- `Λχ(n) = χ(n) Λ(n)` as a real sequence. -/
def ach (χ : DirichletCharacter ℂ N) (n : ℕ) : ℝ :=
  (χ n).re * ArithmeticFunction.vonMangoldt n

lemma chi_real {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) (n : ℕ) :
    (((χ n).re : ℝ) : ℂ) = χ n := by
  have hsq : χ n ^ 2 = (1 : DirichletCharacter ℂ N) n := by
    rw [← MulChar.pow_apply' χ two_ne_zero, hχ.2]
  by_cases hu : IsUnit (n : ZMod N)
  · rw [MulChar.one_apply hu] at hsq
    have : (χ n - 1) * (χ n + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp this with h | h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  · rw [MulChar.map_nonunit _ hu]; simp

lemma abs_ach (χ : DirichletCharacter ℂ N) (n : ℕ) : |ach χ n| ≤ lam n := by
  have h1 : |(χ n).re| ≤ 1 := (abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have h0 : (0:ℝ) ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [ach, abs_mul, abs_of_nonneg h0]
  calc |(χ n).re| * ArithmeticFunction.vonMangoldt n ≤ 1 * ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_right h1 h0
    _ = lam n := by simp [lam]

lemma ach_zero (χ : DirichletCharacter ℂ N) : ach χ 0 = 0 := by simp [ach]

lemma ach_moderate (χ : DirichletCharacter ℂ N) : Moderate 0 (ach χ) := by
  obtain ⟨C, hC, h⟩ := lam_moderate
  refine ⟨C, hC, fun n hn => (abs_ach χ n).trans ?_⟩
  have := h n hn; rwa [abs_of_nonneg (lam_nonneg n)] at this

lemma psiChi_nat (χ : DirichletCharacter ℂ N) (n : ℕ) : psiChi χ n = pref (ach χ) n := by
  simp [psiChi, pref, ach]

lemma abs_pref_ach (χ : DirichletCharacter ℂ N) (n : ℕ) : |pref (ach χ) n| ≤ pref lam n := by
  unfold pref
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_ach χ i)

/-- `L(s, χ)`. -/
def Lf (χ : DirichletCharacter ℂ N) : ℂ → ℂ := DirichletCharacter.LFunction χ

lemma Lf_diff {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) : Differentiable ℂ (Lf χ) :=
  DirichletCharacter.differentiable_LFunction hχ.1

lemma Lf_two {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) : Lf χ 2 ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ.1) (by norm_num)

lemma ach_series {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (embed (ach χ)) s = - deriv (Lf χ) s / Lf χ s := by
  have he : embed (ach χ) = (fun n : ℕ => χ n) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ) := by
    funext n; simp only [embed, ach, Pi.mul_apply]; push_cast; rw [chi_real hχ]
  have hev : (fun z : ℂ => LSeries (fun n : ℕ => χ n) z) =ᶠ[𝓝 s] Lf χ := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds hs] with z hz
    exact (DirichletCharacter.LFunction_eq_LSeries χ hz).symm
  rw [he, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs, hev.deriv_eq]
  simp only [Lf]
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]

def RA (χ : DirichletCharacter ℂ N) : ℂ → ℂ := remainder 0 (pref (ach χ))

lemma RA_analytic (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1/2 < s.re) :
    AnalyticAt ℂ (RA χ) s :=
  (remainder_diff (l := 0) (a := pref (ach χ)) (ach_moderate χ).next).analyticAt
    (eta_open.mem_nhds (show s ∈ etaDomain from hs))

lemma step_ach (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed (ach χ)) s = s * LSeries (embed (pref (ach χ))) (s+1) + RA χ s := by
  have := step (ach_moderate χ) (ach_zero χ) hs
  simpa [RA] using this

/-! ## The nonnegative sequence -/

lemma uniform_bound {χ : DirichletCharacter ℂ N} {β : ℝ} (hβ : 0 < β)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, -(C * x ^ β) ≤ psiChi χ x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, - pref (ach χ) n ≤ C * (n:ℝ)^β := by
  obtain ⟨C, hC⟩ := hψ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hC)
  have hpM := pref_nonneg M
  refine ⟨max C 0 + pref lam M, by positivity, fun n => ?_⟩
  have hp : 0 ≤ (n:ℝ)^β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ha := abs_pref_ach χ n
  have ha' : - pref (ach χ) n ≤ pref lam n := (neg_le_abs _).trans ha
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [prefix_zero, Real.zero_rpow hβ.ne']
  rcases le_or_gt M n with hMn | hMn
  · have h := hM n hMn
    rw [psiChi_nat] at h
    have : - pref (ach χ) n ≤ C * (n:ℝ)^β := by linarith
    calc - pref (ach χ) n ≤ C * (n:ℝ)^β := this
      _ ≤ max C 0 * (n:ℝ)^β := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ _ := by nlinarith
  · have h1 : (1:ℝ) ≤ (n:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hpos) hβ.le
    have h3 := pref_mono hMn.le
    nlinarith [le_max_right C 0]

/-- `b n = C n^β + ψ(n, χ)`. -/
def b (χ : DirichletCharacter ℂ N) (C β : ℝ) (n : ℕ) : ℝ := C * pw β n + pref (ach χ) n

lemma embed_b (χ : DirichletCharacter ℂ N) (C β : ℝ) :
    embed (b χ C β) = (C:ℂ) • embed (pw β) + embed (pref (ach χ)) := by
  funext n; simp [embed, b]

lemma b_nonneg {χ : DirichletCharacter ℂ N} {C β : ℝ}
    (h : ∀ n : ℕ, - pref (ach χ) n ≤ C * (n:ℝ)^β) (n : ℕ) : 0 ≤ b χ C β n := by
  have := h n; simp only [b, pw]; linarith

lemma b_abscissa {χ : DirichletCharacter ℂ N} {C β : ℝ} (hC : 0 ≤ C) (hβ1 : β ≤ 1)
    (h : ∀ n : ℕ, - pref (ach χ) n ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b χ C β)) ≤ ((2:ℝ) : EReal) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
    ⟨C + (Real.log 4 + 4), fun n hn => ?_⟩
  rw [embed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b_nonneg h n), Real.rpow_one]
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : (n:ℝ)^β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1
  have hψ : pref lam n ≤ (Real.log 4 + 4) * n := by
    rw [← psi_nat]; exact Chebyshev.psi_le_const_mul_self hn0
  have ha := (le_abs_self _).trans (abs_pref_ach χ n)
  simp only [b, pw]
  nlinarith

/-! ## The continuation -/

def H (χ : DirichletCharacter ℂ N) (C β : ℝ) (z : ℂ) : ℂ :=
  C * riemannZeta (z - β) + (- deriv (Lf χ) (z - 1) / Lf χ (z - 1) - RA χ (z - 1)) / (z - 1)

lemma zeta_shift {β : ℝ} {z : ℂ} (hz : β + 1 < z.re) :
    AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - β)) z := by
  have h1 : z - β ≠ 1 := by
    intro e; have := congrArg re e; simp at this; linarith
  exact comp_sub (zeta_analytic h1)

lemma H_analytic {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β : ℝ} (hβ : 1/2 < β)
    {z : ℂ} (hz : β + 1 < z.re) (hL : Lf χ (z - 1) ≠ 0) : AnalyticAt ℂ (H χ C β) z := by
  have h2 : z - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hR : AnalyticAt ℂ (fun z : ℂ => RA χ (z - 1)) z :=
    comp_sub (RA_analytic χ (show 1/2 < (z-1).re by simp; linarith))
  have hD : AnalyticAt ℂ (fun z : ℂ => deriv (Lf χ) (z - 1)) z :=
    comp_sub ((Lf_diff hχ).analyticAt (z - 1)).deriv
  have hLz : AnalyticAt ℂ (fun z : ℂ => Lf χ (z - 1)) z := comp_sub ((Lf_diff hχ).analyticAt _)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact (analyticAt_const.mul (zeta_shift hz)).add
    (((hD.neg.div hLz hL).sub hR).div hl h2)

lemma H_mero {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β : ℝ} (hβ : 1/2 < β)
    {z : ℂ} (hz : β + 1 < z.re) : MeromorphicAt (H χ C β) z := by
  have hR : AnalyticAt ℂ (fun z : ℂ => RA χ (z - 1)) z :=
    comp_sub (RA_analytic χ (show 1/2 < (z-1).re by simp; linarith))
  have hD : AnalyticAt ℂ (fun z : ℂ => deriv (Lf χ) (z - 1)) z :=
    comp_sub ((Lf_diff hχ).analyticAt (z - 1)).deriv
  have hLz : AnalyticAt ℂ (fun z : ℂ => Lf χ (z - 1)) z := comp_sub ((Lf_diff hχ).analyticAt _)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact (analyticAt_const.mul (zeta_shift hz)).meromorphicAt.add
    (((hD.meromorphicAt.neg.div hLz.meromorphicAt).sub hR.meromorphicAt).div hl.meromorphicAt)

lemma H_eq_far {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β : ℝ} (hβ1 : β < 1)
    {z : ℂ} (hz : 5 < z.re) : LSeries (embed (b χ C β)) z = H χ C β z := by
  set s := z - 1 with hsdef
  have hzs : z = s + 1 := by rw [hsdef]; ring
  have hs4 : 4 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs4; norm_num at hs4
  have hsum1 : LSeriesSummable (embed (pw β)) z := pw_summable (by linarith)
  have hsum3 : LSeriesSummable (embed (pref (ach χ))) z :=
    (ach_moderate χ).next.sum (by simp; linarith)
  rw [embed_b, LSeries_add (hsum1.smul _) hsum3, LSeries_smul, pw_series (by linarith)]
  have hm := step_ach χ hs4
  rw [ach_series hχ (by linarith), ← hzs] at hm
  have hL : LSeries (embed (pref (ach χ))) z = (- deriv (Lf χ) s / Lf χ s - RA χ s) / s := by
    rw [eq_div_iff hs0]; linear_combination -hm
  rw [hL, H, ← hsdef]

lemma H_eq_punctured {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β c : ℝ}
    (hβ : 1/2 < β) (hβ1 : β < 1) (hc : β + 1 ≤ c)
    (hL : LSeries.abscissaOfAbsConv (embed (b χ C β)) ≤ (c : EReal))
    {w : ℂ} (hw : c < w.re) :
    H χ C β =ᶠ[𝓝[≠] w] LSeries (embed (b χ C β)) := by
  let U := {z : ℂ | c < z.re}
  have hU : IsPreconnected U := (convex_halfSpace_re_gt c).isPreconnected
  have hHm : MeromorphicOn (H χ C β) U := fun z hz => H_mero hχ hβ (by
    change c < z.re at hz; linarith)
  have hLm : MeromorphicOn (LSeries (embed (b χ C β))) U := fun z hz =>
    (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) from
      hL.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).meromorphicAt
  let z₀ : ℂ := (max c 5 + 1 : ℝ)
  have hz₀ : z₀ ∈ U := by
    change c < (z₀).re; simp only [z₀, ofReal_re]; linarith [le_max_left c 5]
  have hfar : H χ C β =ᶠ[𝓝 z₀] LSeries (embed (b χ C β)) := by
    have ho : IsOpen {z : ℂ | 5 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 5 < z₀.re by
      simp only [z₀, ofReal_re]; linarith [le_max_right c 5])] with z hz
    exact (H_eq_far hχ hβ1 hz).symm
  exact meromorphic_path hU hHm hLm hz₀ hfar hw

/-! ## No zero to the right of the abscissa -/

lemma no_zero_right {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β c : ℝ}
    (hβ : 1/2 < β) (hβ1 : β < 1) (hc : β + 1 ≤ c)
    (habs : LSeries.abscissaOfAbsConv (embed (b χ C β)) ≤ (c : EReal))
    {ρ : ℂ} (hρ : c < ρ.re + 1) (hz : Lf χ ρ = 0) : False := by
  obtain ⟨n, hn, hres⟩ := residue (Lf_diff hχ) (Lf_two hχ) hz
  set w := ρ + 1 with hw
  have hwre : c < w.re := by simp [w]; linarith
  have hpunct := H_eq_punctured hχ hβ hβ1 hc habs hwre
  have hw1 : w - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp [w] at this; linarith
  let K : ℂ → ℂ := fun z =>
    -((z - 1) * (LSeries (embed (b χ C β)) z - C * riemannZeta (z - β))) - RA χ (z - 1)
  have hKc : ContinuousAt K w := by
    have hL := (LSeries_analyticOnNhd (embed (b χ C β)) w (show _ < ((w.re : ℝ) : EReal) from
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hwre))).continuousAt
    have hZ := (zeta_shift (β := β) (show β + 1 < w.re by linarith)).continuousAt
    have hR := (comp_sub (c := 1) (RA_analytic χ (s := w - 1)
      (show 1/2 < (w-1).re by simp [w]; linarith))).continuousAt
    exact (((continuousAt_id.sub continuousAt_const).mul
      (hL.sub (continuousAt_const.mul hZ))).neg).sub hR
  have hne : ∀ᶠ z in 𝓝[≠] w, z - 1 ≠ 0 :=
    nhdsWithin_le_nhds (((continuous_id.sub continuous_const).continuousAt (x := w)).eventually_ne hw1)
  have hGK : (fun z => deriv (Lf χ) (z - 1) / Lf χ (z - 1)) =ᶠ[𝓝[≠] w] K := by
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
  have hGlim : Tendsto (fun y => deriv (Lf χ) y / Lf χ y) (𝓝[≠] ρ) (𝓝 (K w)) := by
    have h1 : Tendsto (fun z => deriv (Lf χ) (z - 1) / Lf χ (z - 1)) (𝓝[≠] w) (𝓝 (K w)) :=
      (hKc.tendsto.mono_left nhdsWithin_le_nhds).congr' hGK.symm
    refine (h1.comp hshift).congr fun y => ?_
    simp
  have hsub : Tendsto (fun y : ℂ => y - ρ) (𝓝[≠] ρ) (𝓝 0) := by
    have h : Tendsto (fun y : ℂ => y - ρ) (𝓝 ρ) (𝓝 (ρ - ρ)) :=
      (continuous_id.sub continuous_const).tendsto ρ
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun y => (y - ρ) * deriv (Lf χ) y / Lf χ y) (𝓝[≠] ρ) (𝓝 0) := by
    have := hsub.mul hGlim
    rw [zero_mul] at this
    exact this.congr fun y => by ring
  have := tendsto_nhds_unique hres hzero
  have : n = 0 := by exact_mod_cast this
  omega

/-! ## The sign step at a real zero on the abscissa -/

lemma no_real_zero_at_abscissa {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β a : ℝ}
    (hβ : 1/2 < β) (hβ1 : β < 1) (ha : β + 1 < a)
    (hg : 0 ≤ embed (b χ C β))
    (e : LSeries.abscissaOfAbsConv (embed (b χ C β)) = a)
    (hz : Lf χ ((a:ℂ) - 1) = 0) : False := by
  set σ₀ : ℂ := (a:ℂ) - 1 with hσ₀
  obtain ⟨n, hn, hres⟩ := residue (Lf_diff hχ) (Lf_two hχ) hz
  -- `Q z = (z−a)·(−L′/L(z−1)) → −n` along `𝓝[≠] a`
  have hshift : Tendsto (fun y : ℂ => y - 1) (𝓝[≠] (a:ℂ)) (𝓝[≠] σ₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun h => hy (sub_left_inj.mp h)
  have hQ : Tendsto (fun z : ℂ => -((z - a) * deriv (Lf χ) (z - 1) / Lf χ (z - 1)))
      (𝓝[≠] (a:ℂ)) (𝓝 (-(n:ℂ))) := by
    refine (hres.comp hshift).neg.congr fun z => ?_
    simp only [Function.comp, σ₀]; ring_nf
  -- `E z = (z−a)((z−1) C ζ(z−β) − R(z−1))` is continuous at `a` and vanishes there
  let E : ℂ → ℂ := fun z => (z - a) * ((z - 1) * (C * riemannZeta (z - β)) - RA χ (z - 1))
  have hEc : ContinuousAt E (a:ℂ) := by
    have hZ := (zeta_shift (β := β) (z := (a:ℂ)) (by simpa using ha)).continuousAt
    have hR := (comp_sub (c := 1) (RA_analytic χ (s := (a:ℂ) - 1)
      (show 1/2 < ((a:ℂ)-1).re by simp; linarith))).continuousAt
    exact (continuousAt_id.sub continuousAt_const).mul
      (((continuousAt_id.sub continuousAt_const).mul (continuousAt_const.mul hZ)).sub hR)
  have hE : Tendsto E (𝓝[≠] (a:ℂ)) (𝓝 0) := by
    have h := hEc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(a:ℂ)}ᶜ))
    simpa [E] using h
  -- along real `t ↓ a`
  have hreal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] a) (𝓝[≠] (a:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => (ne_of_gt ht) (ofReal_injective h)
  have hlim : Tendsto (fun t : ℝ => ((t:ℂ) - a) * ((t:ℂ) - 1) * LSeries (embed (b χ C β)) t)
      (𝓝[>] a) (𝓝 (-(n:ℂ) + 0)) := by
    refine ((hQ.comp hreal).add (hE.comp hreal)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : a < t := ht
    have hta : ((t:ℂ) - 1) ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith
    have hL : Lf χ ((t:ℂ) - 1) ≠ 0 := fun h0 =>
      no_zero_right hχ hβ hβ1 ha.le e.le (ρ := (t:ℂ) - 1) (by simp; linarith) h0
    have hpunct := H_eq_punctured hχ hβ hβ1 ha.le e.le (w := (t:ℂ)) (by simpa using ht')
    have hHt : H χ C β t = LSeries (embed (b χ C β)) t :=
      eq_of_punctured hpunct (H_analytic hχ hβ (by simp; linarith) hL).continuousAt
        (LSeries_analyticOnNhd _ _ (show _ < (((t:ℂ).re : ℝ) : EReal) by
          rw [e]; simpa using ht')).continuousAt
    simp only [Function.comp, E]
    rw [← hHt, H]
    field_simp
    ring
  have hre : Tendsto (fun t : ℝ => (((t:ℂ) - a) * ((t:ℂ) - 1) * LSeries (embed (b χ C β)) t).re)
      (𝓝[>] a) (𝓝 (-(n:ℝ))) := by
    have := (continuous_re.tendsto _).comp hlim
    rw [show (-(n:ℂ) + 0).re = -(n:ℝ) by simp] at this
    exact this
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] a,
      0 ≤ (((t:ℂ) - a) * ((t:ℂ) - 1) * LSeries (embed (b χ C β)) t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : a < t := ht
    have hL0 : 0 ≤ LSeries (embed (b χ C β)) t :=
      tsum_nonneg fun k => LSeries.term_nonneg (hg k) t
    have h1 : (0:ℂ) ≤ (t:ℂ) - a := by
      rw [show (t:ℂ) - a = ((t - a : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_le_real.mpr (by linarith)
    have h2 : (0:ℂ) ≤ (t:ℂ) - 1 := by
      rw [show (t:ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.zero_le_real.mpr (by linarith)
    exact (Complex.nonneg_iff.mp (mul_nonneg (mul_nonneg h1 h2) hL0)).1
  have := ge_of_tendsto hre hpos
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-! ## Main theorem -/

theorem quad_lower {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {β : ℝ}
    (hβ : 1/2 < β) (hβ1 : β < 1)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, -(C * x ^ β) ≤ psiChi χ x)
    {ρ : ℂ} (hρ : β < ρ.re) : DirichletCharacter.LFunction χ ρ ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := uniform_bound (by linarith) hψ
  have hb2 := b_abscissa (χ := χ) hC hβ1.le hb
  have hg : 0 ≤ embed (b χ C β) := fun n => Complex.zero_le_real.mpr (b_nonneg hb n)
  intro hz
  have hz' : Lf χ ρ = 0 := hz
  generalize e : LSeries.abscissaOfAbsConv (embed (b χ C β)) = r at hb2
  cases r with
  | bot => exact no_zero_right hχ hβ hβ1 le_rfl (by rw [e]; exact bot_le) (by linarith) hz'
  | top => exact (EReal.coe_lt_top _).not_ge hb2
  | coe a =>
    rcases le_or_gt a (β + 1) with hab | hab
    · exact no_zero_right hχ hβ hβ1 le_rfl (by rw [e]; exact EReal.coe_le_coe_iff.mpr hab)
        (by linarith) hz'
    · have ha2 : a ≤ 2 := EReal.coe_le_coe_iff.mp hb2
      by_cases hL : Lf χ ((a:ℂ) - 1) = 0
      · exact no_real_zero_at_abscissa hχ hβ hβ1 hab hg e hL
      · have han : AnalyticAt ℂ (H χ C β) (a:ℂ) := H_analytic hχ hβ (by simpa using hab) hL
        apply landau hg e han
        filter_upwards [han.eventually_analyticAt] with z hzH hza
        have hpunct := H_eq_punctured hχ hβ hβ1 hab.le e.le hza
        exact eq_of_punctured hpunct hzH.continuousAt
          (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) by
            rw [e]; exact EReal.coe_lt_coe_iff.mpr hza)).continuousAt

/-- **`QuadLowerBridge` holds.** -/
theorem quadLowerBridge : QuadLowerBridge := by
  intro N _ χ hχ β hβ hβ1 hψ ρ hρ
  exact quad_lower hχ hβ hβ1 hψ hρ

end
end AegisOmega.QuadBridge

#print axioms AegisOmega.QuadBridge.quadLowerBridge
