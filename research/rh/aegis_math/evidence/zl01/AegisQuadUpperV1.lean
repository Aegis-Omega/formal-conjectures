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

import AegisQuadLowerV1

/-!
# AEGIS Ω: proof of `QuadUpperBridge`

For a quadratic Dirichlet character `χ`, an upper bound `ψ(x, χ) ≤ C x^β`
(`1/2 < β < 1`) implies: every non-real zero ρ of `L(s, χ)` with `Re ρ > β`
has a real zero `σ₀` of `L(s, χ)` with `Re ρ ≤ σ₀ < 1`.

Bridge: `b n = C n^β − ψ(n, χ) ≥ 0`, continuation
`C ζ(z−β) + (L′/L(z−1) + R(z−1))/(z−1)`. With `a` the abscissa of `L(b)`:

* `a ≤ β + 1`: there is no zero with `Re ρ > β` at all;
* `a > β + 1` and `L(a−1) ≠ 0`: Landau's theorem (`landau`) is violated;
* `a > β + 1` and `L(a−1) = 0`: `σ₀ = a − 1` is a real zero, and every zero
  `ρ` has `Re ρ ≤ σ₀` (zeros right of the abscissa are excluded as in ZL-01).

Here a real zero (a Siegel zero) is *not* excluded: with an upper bound the
pole at `a` has the sign a nonnegative series allows.
-/

namespace AegisOmega.QuadBridge.Upper
open Complex Filter Topology Finset
open scoped ComplexOrder
open AegisOmega.Discrete AegisOmega.ZetaLandau AegisOmega.QuadBridge
noncomputable section

variable {N : ℕ} [NeZero N]

lemma uniform_bound {χ : DirichletCharacter ℂ N} {β : ℝ} (hβ : 0 < β)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, psiChi χ x ≤ C * x ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, pref (ach χ) n ≤ C * (n:ℝ)^β := by
  obtain ⟨C, hC⟩ := hψ
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hC)
  have hpM := pref_nonneg M
  refine ⟨max C 0 + pref lam M, by positivity, fun n => ?_⟩
  have hp : 0 ≤ (n:ℝ)^β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have ha' : pref (ach χ) n ≤ pref lam n := (le_abs_self _).trans (abs_pref_ach χ n)
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [prefix_zero, Real.zero_rpow hβ.ne']
  rcases le_or_gt M n with hMn | hMn
  · have h := hM n hMn
    rw [psiChi_nat] at h
    calc pref (ach χ) n ≤ C * (n:ℝ)^β := h
      _ ≤ max C 0 * (n:ℝ)^β := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ _ := by nlinarith
  · have h1 : (1:ℝ) ≤ (n:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hpos) hβ.le
    have h3 := pref_mono hMn.le
    nlinarith [le_max_right C 0]

/-- `b n = C n^β − ψ(n, χ)`. -/
def b (χ : DirichletCharacter ℂ N) (C β : ℝ) (n : ℕ) : ℝ := C * pw β n - pref (ach χ) n

lemma embed_b (χ : DirichletCharacter ℂ N) (C β : ℝ) :
    embed (b χ C β) = (C:ℂ) • embed (pw β) - embed (pref (ach χ)) := by
  funext n; simp [embed, b]

lemma b_nonneg {χ : DirichletCharacter ℂ N} {C β : ℝ}
    (h : ∀ n : ℕ, pref (ach χ) n ≤ C * (n:ℝ)^β) (n : ℕ) : 0 ≤ b χ C β n := by
  have := h n; simp only [b, pw]; linarith

lemma b_abscissa {χ : DirichletCharacter ℂ N} {C β : ℝ} (hC : 0 ≤ C) (hβ1 : β ≤ 1)
    (h : ∀ n : ℕ, pref (ach χ) n ≤ C * (n:ℝ)^β) :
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
  have ha := (neg_le_abs _).trans (abs_pref_ach χ n)
  simp only [b, pw]
  nlinarith

def H (χ : DirichletCharacter ℂ N) (C β : ℝ) (z : ℂ) : ℂ :=
  C * riemannZeta (z - β) + (deriv (Lf χ) (z - 1) / Lf χ (z - 1) + RA χ (z - 1)) / (z - 1)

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
    (((hD.div hLz hL).add hR).div hl h2)

lemma H_mero {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β : ℝ} (hβ : 1/2 < β)
    {z : ℂ} (hz : β + 1 < z.re) : MeromorphicAt (H χ C β) z := by
  have hR : AnalyticAt ℂ (fun z : ℂ => RA χ (z - 1)) z :=
    comp_sub (RA_analytic χ (show 1/2 < (z-1).re by simp; linarith))
  have hD : AnalyticAt ℂ (fun z : ℂ => deriv (Lf χ) (z - 1)) z :=
    comp_sub ((Lf_diff hχ).analyticAt (z - 1)).deriv
  have hLz : AnalyticAt ℂ (fun z : ℂ => Lf χ (z - 1)) z := comp_sub ((Lf_diff hχ).analyticAt _)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact (analyticAt_const.mul (zeta_shift hz)).meromorphicAt.add
    (((hD.meromorphicAt.div hLz.meromorphicAt).add hR.meromorphicAt).div hl.meromorphicAt)

lemma H_eq_far {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {C β : ℝ} (hβ1 : β < 1)
    {z : ℂ} (hz : 5 < z.re) : LSeries (embed (b χ C β)) z = H χ C β z := by
  set s := z - 1 with hsdef
  have hzs : z = s + 1 := by rw [hsdef]; ring
  have hs4 : 4 < s.re := by simp [s]; linarith
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs4; norm_num at hs4
  have hsum1 : LSeriesSummable (embed (pw β)) z := pw_summable (by linarith)
  have hsum3 : LSeriesSummable (embed (pref (ach χ))) z :=
    (ach_moderate χ).next.sum (by simp; linarith)
  rw [embed_b, LSeries_sub (hsum1.smul _) hsum3, LSeries_smul, pw_series (by linarith)]
  have hm := step_ach χ hs4
  rw [ach_series hχ (by linarith), ← hzs] at hm
  have hL : LSeries (embed (pref (ach χ))) z = (- deriv (Lf χ) s / Lf χ s - RA χ s) / s := by
    rw [eq_div_iff hs0]; linear_combination -hm
  rw [hL, H, ← hsdef]
  ring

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
    (z - 1) * (LSeries (embed (b χ C β)) z - C * riemannZeta (z - β)) - RA χ (z - 1)
  have hKc : ContinuousAt K w := by
    have hL := (LSeries_analyticOnNhd (embed (b χ C β)) w (show _ < ((w.re : ℝ) : EReal) from
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hwre))).continuousAt
    have hZ := (zeta_shift (β := β) (show β + 1 < w.re by linarith)).continuousAt
    have hR := (comp_sub (c := 1) (RA_analytic χ (s := w - 1)
      (show 1/2 < (w-1).re by simp [w]; linarith))).continuousAt
    exact ((continuousAt_id.sub continuousAt_const).mul
      (hL.sub (continuousAt_const.mul hZ))).sub hR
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

theorem quad_upper {χ : DirichletCharacter ℂ N} (hχ : IsQuadratic χ) {β : ℝ}
    (hβ : 1/2 < β) (hβ1 : β < 1)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, psiChi χ x ≤ C * x ^ β)
    {ρ : ℂ} (hρ : β < ρ.re) (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ∃ σ₀ : ℝ, ρ.re ≤ σ₀ ∧ σ₀ < 1 ∧ DirichletCharacter.LFunction χ (σ₀ : ℂ) = 0 := by
  obtain ⟨C, hC, hb⟩ := uniform_bound (by linarith) hψ
  have hb2 := b_abscissa (χ := χ) hC hβ1.le hb
  have hg : 0 ≤ embed (b χ C β) := fun n => Complex.zero_le_real.mpr (b_nonneg hb n)
  have hz' : Lf χ ρ = 0 := hz
  generalize e : LSeries.abscissaOfAbsConv (embed (b χ C β)) = r at hb2
  cases r with
  | bot => exact (no_zero_right hχ hβ hβ1 le_rfl (by rw [e]; exact bot_le) (by linarith) hz').elim
  | top => exact ((EReal.coe_lt_top _).not_ge hb2).elim
  | coe a =>
    rcases le_or_gt a (β + 1) with hab | hab
    · exact (no_zero_right hχ hβ hβ1 le_rfl (by rw [e]; exact EReal.coe_le_coe_iff.mpr hab)
        (by linarith) hz').elim
    · have ha2 : a ≤ 2 := EReal.coe_le_coe_iff.mp hb2
      by_cases hL : Lf χ ((a:ℂ) - 1) = 0
      · have hcast : ((a - 1 : ℝ) : ℂ) = (a:ℂ) - 1 := by push_cast; ring
        refine ⟨a - 1, ?_, ?_, ?_⟩
        · by_contra! hlt
          exact no_zero_right hχ hβ hβ1 hab.le e.le (by linarith) hz'
        · rcases lt_or_eq_of_le (show a - 1 ≤ 1 by linarith) with h | h
          · exact h
          · exfalso
            apply DirichletCharacter.LFunction_apply_one_ne_zero hχ.1
            have : ((a - 1 : ℝ) : ℂ) = 1 := by rw [h]; simp
            rw [← this, hcast]; exact hL
        · rw [hcast]; exact hL
      · exfalso
        have han : AnalyticAt ℂ (H χ C β) (a:ℂ) := H_analytic hχ hβ (by simpa using hab) hL
        apply landau hg e han
        filter_upwards [han.eventually_analyticAt] with z hzH hza
        have hpunct := H_eq_punctured hχ hβ hβ1 hab.le e.le hza
        exact eq_of_punctured hpunct hzH.continuousAt
          (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) by
            rw [e]; exact EReal.coe_lt_coe_iff.mpr hza)).continuousAt

/-- **`QuadUpperBridge` holds.** -/
theorem quadUpperBridge : QuadUpperBridge := by
  intro N _ χ hχ β hβ hβ1 hψ ρ hρ _ hz
  exact quad_upper hχ hβ hβ1 hψ hρ hz

/-- **`QuadUpperBridgeNoReal` holds.** -/
theorem quadUpperBridgeNoReal : QuadUpperBridgeNoReal := by
  intro N _ χ hχ β hβ hβ1 hreal hψ ρ hρ hz
  obtain ⟨σ₀, h1, h2, h3⟩ := quad_upper hχ hβ hβ1 hψ hρ hz
  exact hreal σ₀ (by linarith) h2 h3

end
end AegisOmega.QuadBridge.Upper

#print axioms AegisOmega.QuadBridge.Upper.quadUpperBridge
#print axioms AegisOmega.QuadBridge.Upper.quadUpperBridgeNoReal
