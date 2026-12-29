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

import AegisDiscreteV1
import ZetaRealNegV1

/-!
# AEGIS Ω: a one-sided bound on ψ gives a zero-free half-plane for ζ alone

Conditional criterion, Mathlib + AEGIS only (no Alpöge input, no Weil form,
no twist selection, no smoothing of ψ):

  if `ψ(x) − x ≤ C·x^β` for all large real `x`, with `1/2 < β < 1`,
  then `ζ(s) ≠ 0` for `Re s > β`.

Bridge. The AEGIS lemma `landau` takes a nonnegative Dirichlet series, not a
Mellin integral. We do not use `∫ F(x) x^{-s-1} dx`. We use the nonnegative
sequence `b n = C n^β + n − ψ(n)` (ψ at integers, exact) and the exact discrete
Abel summation `AegisOmega.Discrete.step`:
`L(Λ, s) = s · L(ψ, s+1) + R(s)`, with `R` holomorphic on `Re s > 1/2`.
So `L(b, s+1) = C ζ(s+1−β) + ζ(s) + (ζ'/ζ(s) + R(s))/s`. The pole at `s = 1`
is removed by `P(s) = (s−1)ζ(s)`: `ζ + ζ'/(sζ) = E + P'/(sP) + 1/s`.
`ZetaRealNegV1` excludes a real singularity on `(β,1)`.

Provenance of copied lemmas:
* `trunc`, `trunc_sum`, `trunc_diff`, `trunc_eventually`, `nonneg_left`, `landau`:
  verbatim from `research/ideas/mbr/AegisObstructionV1.lean` (pin 8db0e426,
  blob 78f2cc38), the Mathlib-only section before `open New`; namespace renamed.
* `meromorphic_path`: verbatim from the same file (Mathlib-only proof).
* `step`, `remainder`, `remainder_diff`, `Moderate`, `pref`, `embed`: imported
  from `AegisDiscreteV1` (pin 8db0e426, blob 9de9b80b, imports only Mathlib).

The unconditional bound on ψ is not proved here.
-/


namespace AegisOmega.ZetaLandau
open Complex Finset Filter
open scoped ComplexOrder Topology
noncomputable section

private def trunc (g : ℕ → ℂ) (s : Finset ℕ) (n : ℕ) : ℂ := if n ∈ s then g n else 0

private lemma trunc_sum (g : ℕ → ℂ) (s : Finset ℕ) (z : ℂ) :
    LSeries (trunc g s) z = ∑ i ∈ s, LSeries.term g z i := by
  rw [LSeries,tsum_eq_sum (s := s)]
  · exact sum_congr rfl fun i hi => by simp only [LSeries.term_def,trunc,if_pos hi]
  · intro i hi
    simp [LSeries.term_def,trunc,hi]

private lemma trunc_diff (g : ℕ → ℂ) (s : Finset ℕ) :
    Differentiable ℂ (LSeries (trunc g s)) := by
  rw [funext (trunc_sum g s)]
  apply Differentiable.fun_sum
  intro i _
  by_cases hi : i = 0
  · simp [hi,LSeries.term_def]
  have hi' : (i:ℂ) ≠ 0 := by exact_mod_cast hi
  have h : Differentiable ℂ (fun z : ℂ => (i:ℂ)^z) := differentiable_id.const_cpow (Or.inl hi')
  simp only [LSeries.term_def,if_neg hi]
  exact (differentiable_const _).div h fun z => Complex.cpow_ne_zero_iff.mpr (Or.inl hi')

private lemma trunc_eventually (g : ℕ → ℂ) (s : Finset ℕ) :
    trunc g s =ᶠ[atTop] 0 := by
  filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
  have h : n ∉ s := fun he => hn.not_ge (Finset.le_sup (f := id) he)
  simp [trunc,h]

private lemma nonneg_left {H : ℂ → ℂ} {x y r : ℝ}
    (hd : DifferentiableOn ℂ H (Metric.ball (x:ℂ) r))
    (hder : ∀ n, 0 ≤ (-1)^n * iteratedDeriv n H (x:ℂ))
    (hy : y ≤ x) (hxy : x-y < r) : 0 ≤ H (y:ℂ) := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => H (-z)) (Metric.ball (-(x:ℂ)) r) := by
    refine hd.comp differentiable_neg.differentiableOn ?_
    intro z hz
    rw [Metric.mem_ball,← dist_neg_neg (-z),neg_neg]
    exact hz
  have ht : ∀ n, 0 ≤ iteratedDeriv n (fun z => H (-z)) (-(x:ℂ)) := by
    intro n
    simpa only [iteratedDeriv_comp_neg,neg_neg,smul_eq_mul] using hder n
  have hlo : -(x:ℂ) ≤ -(y:ℂ) := neg_le_neg (by exact_mod_cast hy)
  have hhi : -(y:ℂ) ∈ Metric.ball (-(x:ℂ)) r := by
    rw [Metric.mem_ball,dist_neg_neg,dist_comm,dist_eq,← ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hy)]
    exact hxy
  simpa only [neg_neg] using hf.nonneg_of_iteratedDeriv_nonneg ht hlo hhi

set_option maxHeartbeats 750000 in
/-- An absolutely convergent nonnegative Dirichlet series cannot have
a regular analytic continuation across its finite real abscissa. -/
theorem landau {g : ℕ → ℂ} (hg : 0 ≤ g) {a : ℝ}
    (ha : LSeries.abscissaOfAbsConv g = a) {H : ℂ → ℂ}
    (han : AnalyticAt ℂ H (a:ℂ))
    (he : ∀ᶠ z : ℂ in 𝓝 (a:ℂ), a < z.re → H z = LSeries g z) : False := by
  have hh := han.eventually_analyticAt.and he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  let x := a+r/4
  let y := a-r/4
  have hax : a < x := by dsimp [x]; linarith
  have hya : y < a := by dsimp [y]; linarith
  have hsub : Metric.ball (x:ℂ) (3*r/4) ⊆ Metric.ball (a:ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    refine (dist_triangle z (x:ℂ) (a:ℂ)).trans_lt ?_
    rw [dist_eq (x:ℂ),← ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hax.le)]
    dsimp [x] at *
    linarith
  have hsum : LSeriesSummable g (y:ℂ) := by
    refine summable_norm_iff.mp (summable_of_sum_le (c := (H y).re)
      (fun n => norm_nonneg _) ?_)
    intro s
    let u := trunc g s
    have hu := trunc_eventually g s
    have hn : 0 ≤ g-u := by
      intro n
      simp only [Pi.zero_apply,Pi.sub_apply,u,trunc]
      split
      · simp
      · rw [sub_zero]; exact hg n
    have hq : LSeries.abscissaOfAbsConv (g-u) = a := by
      rw [← ha]
      exact LSeries.abscissaOfAbsConv_congr' (by
        filter_upwards [hu] with i hi
        simp [u,hi])
    have hd : DifferentiableOn ℂ (fun z => H z - LSeries u z) (Metric.ball (x:ℂ) (3*r/4)) :=
      (show DifferentiableOn ℂ H _ from fun z hz =>
        (hs (hsub hz)).1.differentiableAt.differentiableWithinAt).sub (trunc_diff g s).differentiableOn
    have heq : (fun z => H z - LSeries u z) =ᶠ[𝓝 (x:ℂ)] LSeries (g-u) := by
      have hop : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [Metric.ball_mem_nhds (x:ℂ) (show 0 < 3*r/4 by positivity),
        hop.mem_nhds (show (x:ℂ) ∈ _ from hax)] with z hz hzz
      have hzg : LSeriesSummable g z :=
        LSeriesSummable_of_abscissaOfAbsConv_lt_re (by rw [ha]; exact EReal.coe_lt_coe_iff.mpr hzz)
      have hzu : LSeriesSummable u z :=
        LSeriesSummable_zero.congr' z hu.symm
      rw [LSeries_sub hzg hzu,(hs (hsub hz)).2 hzz]
    have hd' : ∀ n, 0 ≤ (-1)^n * iteratedDeriv n (fun z => H z - LSeries u z) x := by
      intro n
      rw [heq.iteratedDeriv_eq n]
      exact LSeries.iteratedDeriv_alternating hn (by rw [hq]; exact EReal.coe_lt_coe_iff.mpr hax) n
    have hb : x-y < 3*r/4 := by dsimp [x,y]; linarith only [hr]
    have hv : LSeries u (y:ℂ) ≤ H (y:ℂ) :=
      sub_nonneg.mp (nonneg_left (x := x) (y := y) hd hd' (hya.trans hax).le hb)
    have hv' := (Complex.le_def.mp hv).1
    rw [trunc_sum,Complex.re_sum] at hv'
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hv'
    have hi : 0 ≤ LSeries.term g (y:ℂ) i := LSeries.term_nonneg (hg i) y
    exact (Complex.re_eq_norm.mpr hi).symm
  have hle := hsum.abscissaOfAbsConv_le
  rw [ha,ofReal_re,EReal.coe_le_coe_iff] at hle
  exact hya.not_ge hle

end
end AegisOmega.ZetaLandau

namespace AegisOmega.ZetaLandau
open Complex Filter Topology

lemma meromorphic_path {U : Set ℂ} (hu : IsPreconnected U) {f g : ℂ → ℂ}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) {z : ℂ} (hz : z ∈ U)
    (he : f =ᶠ[𝓝 z] g) {w : ℂ} (hw : w ∈ U) : f =ᶠ[𝓝[≠] w] g := by
  let A := {x | ∀ᶠ y in 𝓝[≠] x, f y = g y}
  let B := {x | ∀ᶠ y in 𝓝[≠] x, f y ≠ g y}
  have ho : IsOpen A := isOpen_setOfPred_eventually_nhdsWithin
  have hp : IsOpen B := isOpen_setOfPred_eventually_nhdsWithin
  have hc : U ⊆ A ∪ B := by
    intro x hx
    by_cases h : f =ᶠ[𝓝[≠] x] g
    · exact .inl h
    right
    exact not_frequently.mp (mt ((hf x hx).frequently_eq_iff_eventuallyEq (hg x hx)).mp h)
  have hd : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change ∀ᶠ y in 𝓝[≠] x, f y = g y at hx
    change ∀ᶠ y in 𝓝[≠] x, f y ≠ g y at hy
    obtain ⟨y,hy₁,hy₂⟩ := (Filter.Eventually.and hx hy).exists
    exact hy₂ hy₁
  exact hu.subset_left_of_subset_union ho hp hd hc
    ⟨z,hz,he.filter_mono nhdsWithin_le_nhds⟩ hw

end AegisOmega.ZetaLandau

namespace AegisOmega.ZetaLandau
open Complex Filter Topology Finset
open scoped ComplexOrder
open AegisOmega.Discrete
noncomputable section

/-! ## Regularisation of ζ at `s = 1` -/

/-- `ζ(s) − 1/(s−1)`, completed at `1` by Euler's constant. -/
def E : ℂ → ℂ :=
  Function.update (fun s => riemannZeta s - 1 / (s - 1)) 1 (Real.eulerMascheroniConstant : ℂ)

lemma E_of_ne {s : ℂ} (hs : s ≠ 1) : E s = riemannZeta s - 1 / (s - 1) :=
  Function.update_of_ne hs _ _

lemma E_diffAt_ne {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ E z := by
  have hev : (fun s => riemannZeta s - 1 / (s - 1)) =ᶠ[𝓝 z] E := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with s hs using (E_of_ne hs).symm
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev.symm
  exact (differentiableAt_riemannZeta hz).sub
    ((differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz))

lemma E_differentiable : Differentiable ℂ E := by
  intro z
  by_cases hz : z = 1
  · subst hz
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with s hs using E_diffAt_ne hs
    · exact continuousAt_update_same.mpr tendsto_riemannZeta_sub_one_div
  · exact E_diffAt_ne hz

/-- `P(s) = (s−1) ζ(s)`, entire. -/
def P (s : ℂ) : ℂ := 1 + (s - 1) * E s

lemma P_differentiable : Differentiable ℂ P :=
  (differentiable_const _).add ((differentiable_id.sub_const 1).mul E_differentiable)

lemma P_analytic (z : ℂ) : AnalyticAt ℂ P z := P_differentiable.analyticAt z

lemma P_of_ne {s : ℂ} (hs : s ≠ 1) : P s = (s - 1) * riemannZeta s := by
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [P, E_of_ne hs]; field_simp; ring

lemma P_one : P 1 = 1 := by simp [P]

lemma P_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : P s ≠ 0 := by
  by_cases h : s = 1
  · rw [h, P_one]; exact one_ne_zero
  rw [P_of_ne h]
  exact mul_ne_zero (sub_ne_zero.mpr h) (riemannZeta_ne_zero_of_one_le_re hs)

lemma P_ne_zero_real {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : P x ≠ 0 := by
  rcases h1.lt_or_eq with h1 | h1
  · have hx : (x:ℂ) ≠ 1 := by exact_mod_cast h1.ne
    rw [P_of_ne hx]
    exact mul_ne_zero (sub_ne_zero.mpr hx) (AegisOmega.ZetaReal.riemannZeta_ofReal_ne_zero h0 h1)
  · rw [h1, ofReal_one, P_one]; exact one_ne_zero

lemma deriv_P_of_ne {s : ℂ} (hs : s ≠ 1) :
    deriv P s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have hev : P =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz using P_of_ne hz
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun z => (z - 1) * riemannZeta z)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  rw [h1.deriv]; ring

lemma zeta_analytic {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ riemannZeta w := by
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact hd.analyticAt (isOpen_compl_singleton.mem_nhds hw)

/-! ## The von Mangoldt sequence and its exact discrete Abel summation -/

def lam (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n

lemma lam_zero : lam 0 = 0 := by simp [lam]

lemma lam_nonneg (n : ℕ) : 0 ≤ lam n := ArithmeticFunction.vonMangoldt_nonneg

lemma lam_moderate : Moderate 0 lam := by
  refine ⟨4, by norm_num, fun n hn => ?_⟩
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_of_nonneg (lam_nonneg n)]
  have h1 : lam n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have h2 := Real.log_le_rpow_div hn' (show (0:ℝ) < 1/4 by norm_num)
  simp only [Nat.cast_zero, zero_add]
  calc lam n ≤ (n:ℝ)^((1:ℝ)/4) / (1/4) := h1.trans h2
    _ = 4 * (n:ℝ)^((1:ℝ)/4) := by ring

def R : ℂ → ℂ := remainder 0 (pref lam)

lemma comp_sub {f : ℂ → ℂ} {z c : ℂ} (h : AnalyticAt ℂ f (z - c)) :
    AnalyticAt ℂ (fun w => f (w - c)) z := by
  have hl : AnalyticAt ℂ (fun w : ℂ => w - c) z := by fun_prop
  exact h.comp_of_eq hl rfl

lemma R_analytic {s : ℂ} (hs : 1/2 < s.re) : AnalyticAt ℂ R s :=
  (remainder_diff (l := 0) (a := pref lam) lam_moderate.next).analyticAt
    (eta_open.mem_nhds (show s ∈ etaDomain from hs))

lemma psi_nat (n : ℕ) : Chebyshev.psi n = pref lam n := by
  simp [Chebyshev.psi, pref, lam]

lemma pref_mono {m n : ℕ} (h : m ≤ n) : pref lam m ≤ pref lam n := by
  have := prefix_sub h lam
  have hs : 0 ≤ ∑ i ∈ Ioc m n, lam i := sum_nonneg fun i _ => lam_nonneg i
  linarith

lemma pref_nonneg (n : ℕ) : 0 ≤ pref lam n := by
  have := pref_mono (Nat.zero_le n); rwa [prefix_zero] at this

/-- `L(ψ, s+1) · s = −ζ'/ζ(s) − R(s)` for `Re s > 4`. -/
lemma psi_series {s : ℂ} (hs : 4 < s.re) :
    LSeries (embed lam) s = s * LSeries (embed (pref lam)) (s+1) + R s := by
  have := step lam_moderate lam_zero hs
  simpa [R] using this

lemma lam_series {s : ℂ} (hs : 1 < s.re) :
    LSeries (embed lam) s = - deriv riemannZeta s / riemannZeta s :=
  ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

/-! ## Power sequences -/

def pw (γ : ℝ) (n : ℕ) : ℝ := (n:ℝ)^γ

lemma pw_abscissa (γ : ℝ) : LSeries.abscissaOfAbsConv (embed (pw γ)) ≤ ((γ + 1 : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨1, fun n _ => ?_⟩
  rw [embed, Complex.norm_real, Real.norm_eq_abs, pw,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul]

lemma pw_summable {γ : ℝ} {w : ℂ} (h : γ + 1 < w.re) : LSeriesSummable (embed (pw γ)) w :=
  LSeriesSummable_of_abscissaOfAbsConv_lt_re
    ((pw_abscissa γ).trans_lt (EReal.coe_lt_coe_iff.mpr h))

lemma pw_series {γ : ℝ} {w : ℂ} (h : γ + 1 < w.re) :
    LSeries (embed (pw γ)) w = riemannZeta (w - γ) := by
  have hre : 1 < (w - γ).re := by simp; linarith
  have hne : w - γ ≠ 0 := by intro e; rw [e, zero_re] at hre; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hre, LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  split_ifs with hn
  · subst hn; simp [zero_cpow hne]
  · have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [embed, pw, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast, cpow_sub _ _ hn',
      one_div_div]

/-! ## The nonnegative sequence -/

/-- Enlarging the constant on the initial segment. -/
lemma uniform_bound {β : ℝ} (hβ : 0 < β)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Chebyshev.psi x - x ≤ C * x ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, pref lam n - n ≤ C * (n:ℝ)^β := by
  obtain ⟨C, hC⟩ := hψ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hC)
  refine ⟨max C 0 + pref lam N, add_nonneg (le_max_right _ _) (pref_nonneg N), fun n => ?_⟩
  have hp : 0 ≤ (n:ℝ)^β := Real.rpow_nonneg (Nat.cast_nonneg n) _
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [prefix_zero, Real.zero_rpow hβ.ne']
  rcases le_or_gt N n with hNn | hNn
  · have h := hN n hNn
    rw [psi_nat] at h
    calc pref lam n - n ≤ C * (n:ℝ)^β := h
      _ ≤ max C 0 * (n:ℝ)^β := mul_le_mul_of_nonneg_right (le_max_left _ _) hp
      _ ≤ _ := by nlinarith [pref_nonneg N]
  · have h1 : (1:ℝ) ≤ (n:ℝ)^β := Real.one_le_rpow (by exact_mod_cast hpos) hβ.le
    have h2 := pref_mono hNn.le
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [pref_nonneg N, le_max_right C 0]

/-- `b n = C n^β + n − ψ(n)`. -/
def b (C β : ℝ) (n : ℕ) : ℝ := C * pw β n + pw 1 n - pref lam n

lemma embed_b (C β : ℝ) :
    embed (b C β) = (C:ℂ) • embed (pw β) + embed (pw 1) - embed (pref lam) := by
  funext n; simp [embed, b]

lemma b_nonneg {C β : ℝ} (h : ∀ n : ℕ, pref lam n - n ≤ C * (n:ℝ)^β) (n : ℕ) :
    0 ≤ b C β n := by
  have := h n; simp only [b, pw, Real.rpow_one]; linarith

lemma b_abscissa {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (h : ∀ n : ℕ, pref lam n - n ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b C β)) ≤ ((2:ℝ) : EReal) := by
  rw [show (2:ℝ) = 1 + 1 by norm_num, EReal.coe_add, EReal.coe_one]
  refine LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow ⟨C + 1, fun n hn => ?_⟩
  rw [embed, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b_nonneg h n), Real.rpow_one]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hle : (n:ℝ)^β ≤ n := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1
  simp only [b, pw, Real.rpow_one]
  nlinarith [pref_nonneg n]

/-! ## The continuation `H` -/

/-- Part of the continuation that is holomorphic on `Re z > β+1`. -/
def A (C β : ℝ) (z : ℂ) : ℂ :=
  C * riemannZeta (z - β) + E (z - 1) + (1 + R (z - 1)) / (z - 1)

/-- The logarithmic-derivative part, `P'(y) / (y P(y))`. -/
def B (y : ℂ) : ℂ := deriv P y / (y * P y)

def H (C β : ℝ) (z : ℂ) : ℂ := A C β z + B (z - 1)

lemma A_analytic {C β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re) :
    AnalyticAt ℂ (A C β) z := by
  have h1 : z - β ≠ 1 := by
    intro e; have := congrArg re e; simp at this; linarith
  have h2 : z - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  have hR : AnalyticAt ℂ (fun z : ℂ => R (z - 1)) z :=
    comp_sub (R_analytic (show 1/2 < (z-1).re by simp; linarith))
  have hZ : AnalyticAt ℂ (fun z : ℂ => riemannZeta (z - β)) z := comp_sub (zeta_analytic h1)
  have hE : AnalyticAt ℂ (fun z : ℂ => E (z - 1)) z := comp_sub (E_differentiable.analyticAt _)
  have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
  exact ((analyticAt_const.mul hZ).add hE).add ((analyticAt_const.add hR).div hl h2)

lemma B_analytic {y : ℂ} (hy : y ≠ 0) (hP : P y ≠ 0) : AnalyticAt ℂ B y :=
  ((P_analytic y).deriv).div (analyticAt_id.mul (P_analytic y)) (mul_ne_zero hy hP)

lemma B_mero (y : ℂ) : MeromorphicAt B y :=
  ((P_analytic y).deriv.meromorphicAt).div ((analyticAt_id.mul (P_analytic y)).meromorphicAt)

lemma H_mero {C β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re) :
    MeromorphicAt (H C β) z := by
  have hB : MeromorphicAt (fun z : ℂ => B (z - 1)) z := by
    have hl : AnalyticAt ℂ (fun w : ℂ => w - 1) z := by fun_prop
    exact MeromorphicAt.comp_analyticAt (g := fun w : ℂ => w - 1) (B_mero (z - 1)) hl
  exact (A_analytic hβ hz).meromorphicAt.add hB

lemma H_analytic {C β : ℝ} (hβ : 1/2 < β) {z : ℂ} (hz : β + 1 < z.re)
    (hP : P (z - 1) ≠ 0) : AnalyticAt ℂ (H C β) z := by
  have h2 : z - 1 ≠ 0 := by
    intro e; have := congrArg re e; simp at this; linarith
  exact (A_analytic hβ hz).add (comp_sub (B_analytic h2 hP))

/-- The exact identity on `Re z > 5`. -/
lemma H_eq_far {C β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1) {z : ℂ} (hz : 5 < z.re) :
    LSeries (embed (b C β)) z = H C β z := by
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
  rw [embed_b, LSeries_sub ((hsum1.smul _).add hsum2) hsum3, LSeries_add (hsum1.smul _) hsum2,
    LSeries_smul, pw_series (by linarith), pw_series (by linarith)]
  have hpsi := psi_series hs4
  rw [lam_series (by linarith), ← hzs] at hpsi
  have hL : LSeries (embed (pref lam)) z = (- deriv riemannZeta s / riemannZeta s - R s) / s := by
    rw [eq_div_iff hs0]; linear_combination -hpsi
  rw [hL, H, A, B, ← hsdef, E_of_ne hs1, deriv_P_of_ne hs1, P_of_ne hs1]
  have hz1 : z - (1:ℝ) = s := by push_cast; rfl
  rw [hz1]
  have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

/-- Continuous functions that agree on a punctured neighbourhood agree at the point. -/
lemma eq_of_punctured {f g : ℂ → ℂ} {w : ℂ} (he : f =ᶠ[𝓝[≠] w] g)
    (hf : ContinuousAt f w) (hg : ContinuousAt g w) : f w = g w :=
  tendsto_nhds_unique (hf.continuousWithinAt.tendsto)
    ((hg.continuousWithinAt.tendsto).congr' he.symm)

/-- `H = L(b)` on a punctured neighbourhood of every point of `Re z > c`, `c ≥ β+1`,
provided `L(b)` is holomorphic there. -/
lemma H_eq_punctured {C β c : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1) (hc : β + 1 ≤ c)
    (hL : LSeries.abscissaOfAbsConv (embed (b C β)) ≤ (c : EReal))
    {w : ℂ} (hw : c < w.re) :
    H C β =ᶠ[𝓝[≠] w] LSeries (embed (b C β)) := by
  let U := {z : ℂ | c < z.re}
  have hU : IsPreconnected U := (convex_halfSpace_re_gt c).isPreconnected
  have hHm : MeromorphicOn (H C β) U := fun z hz => H_mero hβ (by
    change c < z.re at hz; linarith)
  have hLm : MeromorphicOn (LSeries (embed (b C β))) U := fun z hz =>
    (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) from
      hL.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).meromorphicAt
  let z₀ : ℂ := (max c 5 + 1 : ℝ)
  have hz₀ : z₀ ∈ U := by
    change c < (z₀).re; simp only [z₀, ofReal_re]; linarith [le_max_left c 5]
  have hfar : H C β =ᶠ[𝓝 z₀] LSeries (embed (b C β)) := by
    have ho : IsOpen {z : ℂ | 5 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 5 < z₀.re by
      simp only [z₀, ofReal_re]; linarith [le_max_right c 5])] with z hz
    exact (H_eq_far hβ hβ1 hz).symm
  exact meromorphic_path hU hHm hLm hz₀ hfar hw

/-! ## Step 1: the abscissa of `b` is at most `β+1` -/

theorem abscissa_le {C β : ℝ} (hC : 0 ≤ C) (hβ : 1/2 < β) (hβ1 : β < 1)
    (h : ∀ n : ℕ, pref lam n - n ≤ C * (n:ℝ)^β) :
    LSeries.abscissaOfAbsConv (embed (b C β)) ≤ ((β + 1 : ℝ) : EReal) := by
  have hb2 := b_abscissa hC (by linarith) hβ1.le h
  have hg : 0 ≤ embed (b C β) := fun n => Complex.zero_le_real.mpr (b_nonneg h n)
  by_contra! hlt
  generalize e : LSeries.abscissaOfAbsConv (embed (b C β)) = r at hlt hb2
  cases r with
  | bot => exact not_lt_of_ge bot_le hlt
  | top => exact (EReal.coe_lt_top _).not_ge hb2
  | coe a =>
    have ha : β + 1 < a := EReal.coe_lt_coe_iff.mp hlt
    have ha2 : a ≤ 2 := EReal.coe_le_coe_iff.mp hb2
    have hP : P ((a:ℂ) - 1) ≠ 0 := by
      have := P_ne_zero_real (x := a - 1) (by linarith) (by linarith)
      simpa using this
    have han : AnalyticAt ℂ (H C β) (a:ℂ) := H_analytic hβ (by simpa using ha) hP
    apply landau hg e han
    filter_upwards [han.eventually_analyticAt] with z hz hza
    have hpunct := H_eq_punctured (c := a) hβ hβ1 ha.le e.le hza
    exact eq_of_punctured hpunct hz.continuousAt
      (LSeries_analyticOnNhd _ z (show _ < ((z.re : ℝ) : EReal) by
        rw [e]; exact EReal.coe_lt_coe_iff.mpr hza)).continuousAt

/-! ## Step 2: a zero of ζ in `Re s > β` would be a pole of `B` -/

lemma P_not_locally_zero (ρ : ℂ) : ¬ ∀ᶠ z in 𝓝 ρ, P z = 0 := by
  intro h
  have hz := (show AnalyticOnNhd ℂ P Set.univ from fun z _ => P_analytic z).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ ρ) h (Set.mem_univ 1)
  rw [P_one] at hz
  exact one_ne_zero hz

/-- Near a zero `ρ` of `P`, `(y − ρ) P'(y)/P(y)` tends to the order `n ≥ 1`. -/
lemma logDeriv_residue {ρ : ℂ} (hρ : P ρ = 0) :
    ∃ n : ℕ, 1 ≤ n ∧ Tendsto (fun y => (y - ρ) * deriv P y / P y) (𝓝[≠] ρ) (𝓝 (n:ℂ)) := by
  obtain ⟨n, h, han, hne, heq⟩ :=
    (P_analytic ρ).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (P_not_locally_zero ρ)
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
  have hy' : P =ᶠ[𝓝 y] fun x => (x - ρ)^(m+1) * h x := by
    filter_upwards [hy] with x hx; simpa [smul_eq_mul] using hx
  have hd : deriv P y = ((m+1:ℕ):ℂ) * (y - ρ)^m * h y + (y - ρ)^(m+1) * deriv h y := by
    rw [hy'.deriv_eq]
    have h1 : HasDerivAt (fun x => (x - ρ)^(m+1) * h x)
        ((↑(m+1) * (y - ρ)^(m+1-1) * 1) * h y + (y - ρ)^(m+1) * deriv h y) y :=
      (((hasDerivAt_id' y).sub_const ρ).pow (m+1)).mul hya.differentiableAt.hasDerivAt
    rw [h1.deriv]
    simp only [Nat.add_sub_cancel, mul_one]
  have hP : P y = (y - ρ)^(m+1) * h y := hy'.self_of_nhds
  rw [hd, hP]
  push_cast
  field_simp
  ring

/-! ## Main theorem -/

/-- **Conditional criterion (ζ alone).** A one-sided bound `ψ(x) − x ≤ C x^β` for large
real `x`, `1/2 < β < 1`, implies that ζ has no zeros in `Re s > β`. -/
theorem riemannZeta_ne_zero_of_psi_bound {β : ℝ} (hβ : 1/2 < β) (hβ1 : β < 1)
    (hψ : ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Chebyshev.psi x - x ≤ C * x ^ β)
    {ρ : ℂ} (hρre : β < ρ.re) : riemannZeta ρ ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := uniform_bound (by linarith) hψ
  have habs := abscissa_le hC hβ hβ1 hb
  intro hz
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; simp at hρre; linarith
  have hPρ : P ρ = 0 := by rw [P_of_ne hρ1, hz, mul_zero]
  obtain ⟨n, hn, hres⟩ := logDeriv_residue hPρ
  -- the other side: B has a finite limit at ρ
  set w := ρ + 1 with hw
  have hwre : β + 1 < w.re := by simp [w]; linarith
  have hpunct := H_eq_punctured (c := β + 1) hβ hβ1 le_rfl habs hwre
  have hLc : ContinuousAt (LSeries (embed (b C β))) w :=
    (LSeries_analyticOnNhd _ w (show _ < ((w.re : ℝ) : EReal) from
      habs.trans_lt (EReal.coe_lt_coe_iff.mpr hwre))).continuousAt
  have hAc : ContinuousAt (A C β) w := (A_analytic hβ hwre).continuousAt
  have hshift : Tendsto (fun y : ℂ => y + 1) (𝓝[≠] ρ) (𝓝[≠] w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact fun e => hy (add_right_cancel e)
  have hBlim : Tendsto B (𝓝[≠] ρ)
      (𝓝 (LSeries (embed (b C β)) w - A C β w)) := by
    have h1 : Tendsto (fun z => LSeries (embed (b C β)) z - A C β z) (𝓝[≠] w)
        (𝓝 (LSeries (embed (b C β)) w - A C β w)) :=
      (hLc.sub hAc).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : (fun z => LSeries (embed (b C β)) z - A C β z) =ᶠ[𝓝[≠] w]
        fun z => B (z - 1) := by
      filter_upwards [hpunct] with z hz
      rw [← hz, H]; ring
    have h3 := (h1.congr' h2).comp hshift
    refine h3.congr fun y => ?_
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

end
end AegisOmega.ZetaLandau

#print axioms AegisOmega.ZetaLandau.abscissa_le
#print axioms AegisOmega.ZetaLandau.riemannZeta_ne_zero_of_psi_bound
