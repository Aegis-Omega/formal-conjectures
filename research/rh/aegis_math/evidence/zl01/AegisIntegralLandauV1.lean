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

import Mathlib

/-!
# AEGIS Ω: Landau's theorem for Laplace integrals of nonnegative functions

Mathlib only. Let `g ≥ 0` be measurable on `(0, ∞)` with
`∫ g(v) e^{−σ v} dv < ∞` for every `σ > a`. If the Laplace transform
`L(z) = ∫ g(v) e^{−z v} dv` agrees, on `Re z > a` near `a`, with a function
analytic at the real point `a`, then `g(v) e^{−y v}` is integrable for some
`y < a`. So the real abscissa of a nonnegative Laplace integral is a
singularity of the transform.

This is the integral form of `AegisZetaLandauV1.landau` (which is for
Dirichlet series) and the bridge named as missing there: smoothed prime sums
(Mellin/Laplace integrals) need it, not the series form.

Proof: truncate `g` at `T`. The tail transform has derivatives
`(−1)^n L^{(n)}(x) = ∫ v^n g e^{−x v} ≥ 0` (differentiation under the integral).
Mathlib's `DifferentiableOn.nonneg_of_iteratedDeriv_nonneg` then bounds
`∫_0^T g e^{−y v} ≤ Re H(y)` uniformly in `T`.
-/

namespace AegisOmega.IntegralLandau
open Complex Filter Topology MeasureTheory Set
open scoped ComplexOrder Nat
noncomputable section

/-- `L_n(h)(z) = ∫_{v>0} (−v)^n h(v) e^{−z v} dv`. -/
def Lap (h : ℝ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ v in Ioi (0:ℝ), ((-(v:ℂ))^n * (h v : ℂ)) * cexp (-(z * v))

lemma integ_pow {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v) (hm : Measurable h) {b : ℝ}
    (hint : ∀ σ : ℝ, b < σ → IntegrableOn (fun v => h v * Real.exp (-(σ * v))) (Ioi 0))
    (m : ℕ) {σ : ℝ} (hσ : b < σ) :
    IntegrableOn (fun v => v^m * h v * Real.exp (-(σ * v))) (Ioi 0) := by
  set η := (σ - b) / 2 with hη
  have hηp : 0 < η := by rw [hη]; linarith
  have hi := (hint (σ - η) (by rw [hη]; linarith)).const_mul ((m ! : ℝ) / η^m)
  refine hi.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  have hv0 : (0:ℝ) ≤ v := le_of_lt hv
  have hpe := Real.pow_div_factorial_le_exp (η * v) (mul_nonneg hηp.le hv0) m
  rw [div_le_iff₀ (by positivity), mul_pow] at hpe
  have hvm : v^m ≤ (m ! : ℝ) / η^m * Real.exp (η * v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have hexp : Real.exp (η * v) * Real.exp (-(σ * v)) = Real.exp (-((σ - η) * v)) := by
    rw [← Real.exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := hh v; positivity)]
  calc v^m * h v * Real.exp (-(σ * v))
      ≤ ((m ! : ℝ) / η^m * Real.exp (η * v)) * h v * Real.exp (-(σ * v)) := by
        gcongr; exact hh v
    _ = (m ! : ℝ) / η^m * (h v * Real.exp (-((σ - η) * v))) := by rw [← hexp]; ring

lemma norm_integrand (h : ℝ → ℝ) (hh : ∀ v, 0 ≤ h v) (n : ℕ) (z : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    ‖((-(v:ℂ))^n * (h v : ℂ)) * cexp (-(z * v))‖ = v^n * h v * Real.exp (-(z.re * v)) := by
  rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_exp, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hv,
    abs_of_nonneg (hh v)]
  congr 2
  simp [Complex.mul_re]

lemma integrable_integrand {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v) (hm : Measurable h) {b : ℝ}
    (hint : ∀ σ : ℝ, b < σ → IntegrableOn (fun v => h v * Real.exp (-(σ * v))) (Ioi 0))
    (n : ℕ) {z : ℂ} (hz : b < z.re) :
    IntegrableOn (fun v : ℝ => ((-(v:ℂ))^n * (h v : ℂ)) * cexp (-(z * v))) (Ioi 0) := by
  refine (integ_pow hh hm hint n hz).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  rw [norm_integrand h hh n z (le_of_lt hv)]

lemma hasDerivAt_Lap {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v) (hm : Measurable h) {b : ℝ}
    (hint : ∀ σ : ℝ, b < σ → IntegrableOn (fun v => h v * Real.exp (-(σ * v))) (Ioi 0))
    (n : ℕ) {z₀ : ℂ} (hz : b < z₀.re) :
    HasDerivAt (Lap h n) (Lap h (n+1) z₀) z₀ := by
  set ε := (z₀.re - b) / 2 with hε
  have hεp : 0 < ε := by rw [hε]; linarith
  have hb : b < z₀.re - ε := by rw [hε]; linarith
  let bound : ℝ → ℝ := fun v => v^(n+1) * h v * Real.exp (-((z₀.re - ε) * v))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun z (v : ℝ) => ((-(v:ℂ))^n * (h v : ℂ)) * cexp (-(z * v)))
    (F' := fun z (v : ℝ) => ((-(v:ℂ))^(n+1) * (h v : ℂ)) * cexp (-(z * v)))
    (x₀ := z₀) (bound := bound) (Metric.ball_mem_nhds z₀ hεp)
    (Eventually.of_forall fun z => by fun_prop)
    (integrable_integrand hh hm hint n (by linarith))
    (by fun_prop)
    ?_ (integ_pow hh hm hint (n+1) hb) ?_
  · exact key.2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv z hz => ?_)
    have hv0 : (0:ℝ) ≤ v := le_of_lt hv
    rw [norm_integrand h hh (n+1) z hv0]
    have hre : z₀.re - ε ≤ z.re := by
      have := Metric.mem_ball.mp hz
      have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
        rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
      rw [dist_eq_norm] at this
      linarith [neg_abs_le (z.re - z₀.re)]
    have : Real.exp (-(z.re * v)) ≤ Real.exp (-((z₀.re - ε) * v)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos : 0 ≤ v^(n+1) * h v := by have := hh v; positivity
    exact mul_le_mul_of_nonneg_left this hpos
  · refine Eventually.of_forall fun v z _ => ?_
    have h1 : HasDerivAt (fun z : ℂ => cexp (-(z * v))) (cexp (-(z * v)) * (-(v:ℂ))) z := by
      have := ((hasDerivAt_id z).mul_const (v:ℂ)).neg.cexp
      simpa using this
    have h2 := h1.const_mul ((-(v:ℂ))^n * (h v : ℂ))
    exact h2.congr_deriv (by ring)

lemma iteratedDeriv_Lap {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v) (hm : Measurable h) {b : ℝ}
    (hint : ∀ σ : ℝ, b < σ → IntegrableOn (fun v => h v * Real.exp (-(σ * v))) (Ioi 0))
    (k : ℕ) : ∀ n : ℕ, ∀ z : ℂ, b < z.re → iteratedDeriv k (Lap h n) z = Lap h (n + k) z := by
  induction k with
  | zero => intro n z _; simp
  | succ k ih =>
    intro n z hz
    rw [iteratedDeriv_succ]
    have ho : IsOpen {w : ℂ | b < w.re} := isOpen_lt continuous_const continuous_re
    have hev : iteratedDeriv k (Lap h n) =ᶠ[𝓝 z] Lap h (n + k) := by
      filter_upwards [ho.mem_nhds hz] with w hw
      exact ih n w hw
    rw [hev.deriv_eq, (hasDerivAt_Lap hh hm hint (n + k) hz).deriv, add_assoc]

lemma Lap_real (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (-1)^n * Lap h n x = ((∫ v in Ioi (0:ℝ), v^n * h v * Real.exp (-(x * v)) : ℝ) : ℂ) := by
  rw [Lap, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  push_cast
  have : ((-1:ℂ))^n * (-(v:ℂ))^n = (v:ℂ)^n := by rw [← mul_pow]; simp
  linear_combination ((h v : ℂ) * cexp (-((x:ℂ) * v))) * this

lemma Lap_alternating {h : ℝ → ℝ} (hh : ∀ v, 0 ≤ h v) (n : ℕ) (x : ℝ) :
    0 ≤ (-1)^n * Lap h n x := by
  rw [Lap_real]
  refine Complex.zero_le_real.mpr (setIntegral_nonneg measurableSet_Ioi fun v hv => ?_)
  have := hh v; have hv0 : (0:ℝ) ≤ v := le_of_lt hv; positivity

/-- Copied from `AegisZetaLandauV1` (private there). -/
lemma nonneg_left {H : ℂ → ℂ} {x y r : ℝ}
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

/-- **Landau's theorem for Laplace integrals.** -/
theorem integral_landau {g : ℝ → ℝ} (hg : ∀ v, 0 ≤ g v) (hm : Measurable g) {a : ℝ}
    (hint : ∀ σ : ℝ, a < σ → IntegrableOn (fun v => g v * Real.exp (-(σ * v))) (Ioi 0))
    {H : ℂ → ℂ} (han : AnalyticAt ℂ H (a:ℂ))
    (he : ∀ᶠ z : ℂ in 𝓝 (a:ℂ), a < z.re → H z = Lap g 0 z) :
    ∃ y < a, IntegrableOn (fun v => g v * Real.exp (-(y * v))) (Ioi 0) := by
  have hh := han.eventually_analyticAt.and he
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  let x := a + r/4
  let y := a - r/4
  have hax : a < x := by dsimp [x]; linarith
  have hya : y < a := by dsimp [y]; linarith
  have hsub : Metric.ball (x:ℂ) (3*r/4) ⊆ Metric.ball (a:ℂ) r := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    refine (dist_triangle z (x:ℂ) (a:ℂ)).trans_lt ?_
    rw [dist_eq (x:ℂ),← ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hax.le)]
    dsimp [x] at *
    linarith
  -- truncations
  let gT : ℝ → ℝ → ℝ := fun T => (Iic T).indicator g
  let gR : ℝ → ℝ → ℝ := fun T => (Ioi T).indicator g
  have hgT : ∀ T v, 0 ≤ gT T v := fun T v => indicator_nonneg (fun v _ => hg v) v
  have hgR : ∀ T v, 0 ≤ gR T v := fun T v => indicator_nonneg (fun v _ => hg v) v
  have hmT : ∀ T, Measurable (gT T) := fun T => hm.indicator measurableSet_Iic
  have hmR : ∀ T, Measurable (gR T) := fun T => hm.indicator measurableSet_Ioi
  have hsplit : ∀ T v, g v = gT T v + gR T v := by
    intro T v
    simp only [gT, gR, Set.indicator]
    by_cases h : v ≤ T
    · have : ¬ T < v := not_lt.mpr h
      simp [mem_Iic, mem_Ioi, h, this]
    · have : T < v := lt_of_not_ge h
      simp [mem_Iic, mem_Ioi, h, this]
  have hintR : ∀ T, ∀ σ : ℝ, a < σ →
      IntegrableOn (fun v => gR T v * Real.exp (-(σ * v))) (Ioi 0) := by
    intro T σ hσ
    refine (hint σ hσ).mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgR T v) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right
      (by simp only [gR, Set.indicator]; split <;> simp [hg v]) (Real.exp_pos _).le
  have hintT : ∀ T, ∀ σ : ℝ, a - r < σ →
      IntegrableOn (fun v => gT T v * Real.exp (-(σ * v))) (Ioi 0) := by
    intro T σ _
    have hi := (hint (a+1) (by linarith)).const_mul (Real.exp (|a + 1 - σ| * |T|))
    refine hi.mono' (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv0 : (0:ℝ) ≤ v := le_of_lt hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgT T v) (Real.exp_pos _).le)]
    simp only [gT, Set.indicator]
    split
    · rename_i hvT
      have hvT' : v ≤ |T| := (show v ≤ T from hvT).trans (le_abs_self T)
      have hexp : Real.exp (-(σ * v)) ≤
          Real.exp (|a + 1 - σ| * |T|) * Real.exp (-((a + 1) * v)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : (a + 1 - σ) * v ≤ |a + 1 - σ| * v :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hv0
        have h2 : |a + 1 - σ| * v ≤ |a + 1 - σ| * |T| :=
          mul_le_mul_of_nonneg_left hvT' (abs_nonneg _)
        nlinarith
      calc g v * Real.exp (-(σ * v))
          ≤ g v * (Real.exp (|a + 1 - σ| * |T|) * Real.exp (-((a + 1) * v))) :=
            mul_le_mul_of_nonneg_left hexp (hg v)
        _ = _ := by ring
    · rw [zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hg v) (Real.exp_pos _).le)
  -- the bound for every truncation
  have hbound : ∀ T, ∫ v in Ioi (0:ℝ), gT T v * Real.exp (-(y * v)) ≤ (H y).re := by
    intro T
    let D : ℂ → ℂ := fun z => H z - Lap (gT T) 0 z
    have hd : DifferentiableOn ℂ D (Metric.ball (x:ℂ) (3*r/4)) := by
      intro z hz
      have hre : a - r < z.re := by
        have hz' := Metric.mem_ball.mp hz
        have h2 : |z.re - x| ≤ ‖z - x‖ := by
          rw [← ofReal_re x, ← Complex.sub_re]; exact Complex.abs_re_le_norm _
        rw [dist_eq_norm] at hz'
        dsimp [x] at h2 hz'
        linarith [neg_abs_le (z.re - (a + r/4))]
      exact ((hs (hsub hz)).1.differentiableAt.sub
        (hasDerivAt_Lap (hgT T) (hmT T) (hintT T) 0 hre).differentiableAt).differentiableWithinAt
    have heq : D =ᶠ[𝓝 (x:ℂ)] Lap (gR T) 0 := by
      have hop : IsOpen {z : ℂ | a < z.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [Metric.ball_mem_nhds (x:ℂ) (show 0 < 3*r/4 by positivity),
        hop.mem_nhds (show (x:ℂ) ∈ _ from hax)] with z hz hzz
      have hzz' : a < z.re := hzz
      simp only [D]
      rw [(hs (hsub hz)).2 hzz', sub_eq_iff_eq_add, Lap, Lap, Lap,
        ← integral_add (integrable_integrand (hgR T) (hmR T) (hintR T) 0 hzz')
          (integrable_integrand (hgT T) (hmT T) (hintT T) 0 (by linarith))]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [hsplit T v]; push_cast; ring
    have hder : ∀ n, 0 ≤ (-1)^n * iteratedDeriv n D (x:ℂ) := by
      intro n
      rw [heq.iteratedDeriv_eq n,
        iteratedDeriv_Lap (hgR T) (hmR T) (hintR T) n 0 x (by simpa using hax), zero_add]
      exact Lap_alternating (hgR T) n x
    have hb : x - y < 3*r/4 := by dsimp [x,y]; linarith only [hr]
    have hv := nonneg_left hd hder (hya.trans hax).le hb
    have hv' := (Complex.le_def.mp hv).1
    simp only [D, Complex.zero_re, Complex.sub_re] at hv'
    have hL := Lap_real (gT T) 0 y
    simp only [pow_zero, one_mul] at hL
    rw [hL, Complex.ofReal_re] at hv'
    simpa using hv'
  -- monotone convergence along `T → ∞`
  refine ⟨y, hya, ?_⟩
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((H y).re) 0
    (b := fun n : ℕ => (n:ℝ)) (l := atTop) (fun n => ?_) tendsto_natCast_atTop_atTop ?_
  · have hi := hintT n y (by dsimp [y]; linarith)
    refine (hi.mono_set Ioc_subset_Ioi_self).congr_fun (fun v hv => ?_) measurableSet_Ioc
    simp [gT, hv.2]
  · refine Eventually.of_forall fun n => ?_
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    refine le_trans (le_of_eq ?_) (hbound n)
    rw [← Set.Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [gT, Set.indicator]
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg v) (Real.exp_pos _).le)]
    · simp

end
end AegisOmega.IntegralLandau

#print axioms AegisOmega.IntegralLandau.integral_landau
