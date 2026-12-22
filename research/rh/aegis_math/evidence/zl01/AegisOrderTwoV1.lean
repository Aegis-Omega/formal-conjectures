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

import AegisZeta16V1

/-!
# ZL-23: order-two Riesz means; the last pair mod 64

Generic part: for a real sequence `f` with `|f| ≤ 1`, `f 1 > 0`, the order-two Riesz mean
`H₂(v) = ∑_{k ≤ e^v} f k (e^v - k)²` gives, after two integrations by parts,
`L(σ) = σ(σ+1)(σ+2)/2 · ∫ H₂ e^{-(σ+2)v}` for `σ > 1`. If `0 ≤ H₂ ≤ B e^{2v}`, the right side is
analytic and positive on `σ > 0` (`re_pos_of_riesz2`), which gives `L(x, χ) ≠ 0` through the rotated
real part (`LFunction_ne_zero_of_rot_riesz2`).

Finite check: with `S₀, S₁, S₂` the moments at integers, `H₂(n+θ) = S₂ + 2θS₁ + θ²S₀`
`= a(1-θ)² + 2bθ(1-θ) + cθ²` with `a = S₂(n)`, `b = S₂(n) + S₁(n)`, `c = S₂(n+1)`. For period 64,
`S₂(64q + r) = TD(r) + q·E(r) + q²·G` in `ℤ⁴`; nonnegativity of all coefficients is checked by
kernel `decide` with the interval test of ZL-22.

Instance: the pair `χ(63) = -1, χ(5) ∈ {ζ16^5, ζ16^11}` left open by ZL-22, so that
`LFunction_mod64_ne_zero`: every Dirichlet character `χ ≠ 1` mod 64 has `L(x, χ) ≠ 0` for all real
`x > 0`.

Real points only; RH is not proved.
-/

namespace AegisOmega.OrderTwo
open Complex Set MeasureTheory Filter Topology DirichletCharacter Real
open AegisOmega.IntegralLandau AegisOmega.Rotate AegisOmega.SqrtTwo AegisOmega.Zeta16
noncomputable section

variable (f : ℕ → ℝ)

/-- Order-two Riesz mean at `e^v`. -/
def H2 (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, f k * (Real.exp v - k) ^ 2

/-- Continuous form of `H2` while `⌊e^v⌋ ≤ M`. -/
def K2 (M : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 M, f k * (max (Real.exp v - k) 0) ^ 2

lemma H2_eq_K2 {M : ℕ} {w : ℝ} (hw : ⌊Real.exp w⌋₊ ≤ M) : H2 f w = K2 f M w := by
  unfold H2 K2
  calc _ = ∑ k ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, f k * (max (Real.exp w - k) 0) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : (k : ℝ) ≤ Real.exp w :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) (Nat.floor_le (Real.exp_pos w).le)
        rw [max_eq_left (by linarith)]
    _ = _ := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hw) fun k hk hk' => ?_
        have hlt : ⌊Real.exp w⌋₊ < k := by
          by_contra h; exact hk' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by omega⟩)
        have : Real.exp w < k := (Nat.floor_lt (Real.exp_pos w).le).1 hlt
        rw [max_eq_right (by linarith)]; ring

lemma H2_continuous : Continuous (H2 f) := continuous_iff_continuousAt.2 fun v =>
  (continuous_finsetSum _ fun k _ => continuous_const.mul
    (((Real.continuous_exp.sub continuous_const).max continuous_const).pow 2) :
      Continuous (K2 f ⌊Real.exp v⌋₊)).continuousAt.congr
    (Filter.eventually_of_mem (AegisOmega.Riesz.nhds_floor v) fun w hw =>
      (H2_eq_K2 f (AegisOmega.Riesz.floor_le_of_mem hw)).symm)

lemma H2_hasDerivWithinAt (v : ℝ) :
    HasDerivWithinAt (H2 f) (2 * HF f v * Real.exp v) (Ici v) v := by
  set n := ⌊Real.exp v⌋₊ with hn
  have hL : HasDerivAt (fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k) ^ 2)
      (2 * HF f v * Real.exp v) v := by
    have he : 2 * HF f v * Real.exp v = ∑ k ∈ Finset.Icc 1 n,
        f k * (((2 : ℕ) : ℝ) * (Real.exp v - k) ^ (2 - 1) * Real.exp v) := by
      rw [show HF f v = ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp v - k) from rfl, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [he]
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 n)
      (A := fun k w => f k * (Real.exp w - k) ^ 2)
      (A' := fun k => f k * (((2 : ℕ) : ℝ) * (Real.exp v - k) ^ (2 - 1) * Real.exp v)) (x := v)
      fun k _ => (((Real.hasDerivAt_exp v).sub_const (k : ℝ)).pow 2).const_mul (f k)
  have hev : H2 f =ᶠ[𝓝[≥] v] fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k) ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds (AegisOmega.Riesz.nhds_floor v), self_mem_nhdsWithin]
      with w hw hwv
    have hfl : ⌊Real.exp w⌋₊ = n :=
      le_antisymm (AegisOmega.Riesz.floor_le_of_mem hw) (Nat.floor_le_floor (Real.exp_le_exp.2 hwv))
    simp only [H2, hfl]
  exact hL.hasDerivWithinAt.congr_of_eventuallyEq hev rfl

variable {f}

lemma H2_zero : H2 f 0 = 0 := by simp [H2]

lemma exp_two_mul (v : ℝ) : Real.exp (2 * v) = Real.exp v * Real.exp v := by
  rw [two_mul, Real.exp_add]

lemma exp_three_mul (v : ℝ) : Real.exp (3 * v) = Real.exp v * Real.exp v * Real.exp v := by
  rw [show 3 * v = v + v + v by ring, Real.exp_add, Real.exp_add]

lemma term_abs_le {v : ℝ} {k : ℕ} (hk : k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊) :
    0 ≤ Real.exp v - k ∧ Real.exp v - k ≤ Real.exp v := by
  have hk' : (k : ℝ) ≤ Real.exp v :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) (Nat.floor_le (Real.exp_pos v).le)
  exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) k]⟩

lemma HF_abs_le2 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) : |HF f v| ≤ 1 * Real.exp (2 * v) := by
  rw [one_mul, exp_two_mul, HF]
  calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, |f k * (Real.exp v - k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, Real.exp v := Finset.sum_le_sum fun k hk => by
        obtain ⟨h0, h1⟩ := term_abs_le hk
        rw [abs_mul, abs_of_nonneg h0]
        nlinarith [hf k, abs_nonneg (f k)]
    _ = ⌊Real.exp v⌋₊ * Real.exp v := by simp
    _ ≤ Real.exp v * Real.exp v :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos v).le) (Real.exp_pos v).le

lemma H2_abs_le3 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) : |H2 f v| ≤ 2 * Real.exp (3 * v) := by
  rw [exp_three_mul, H2]
  have hev := (Real.exp_pos v).le
  calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, |f k * (Real.exp v - k) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, Real.exp v * Real.exp v :=
        Finset.sum_le_sum fun k hk => by
        obtain ⟨h0, h1⟩ := term_abs_le hk
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.exp v - k))]
        have h2 : (Real.exp v - k) ^ 2 ≤ Real.exp v * Real.exp v := by nlinarith
        nlinarith [hf k, abs_nonneg (f k), sq_nonneg (Real.exp v - k)]
    _ = ⌊Real.exp v⌋₊ * (Real.exp v * Real.exp v) := by simp
    _ ≤ Real.exp v * (Real.exp v * Real.exp v) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hev) (by positivity)
    _ ≤ 2 * (Real.exp v * Real.exp v * Real.exp v) := by nlinarith [Real.exp_pos v]

lemma g_abs_le2 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) :
    |gF f v * Real.exp v| ≤ 1 * Real.exp (2 * v) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos v), one_mul, exp_two_mul]
  have := gF_abs_le hf v
  rw [one_mul] at this
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos v).le

lemma g2_abs_le3 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) :
    |2 * HF f v * Real.exp v| ≤ 2 * Real.exp (3 * v) := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos v), abs_two, exp_three_mul]
  have := HF_abs_le2 hf v
  rw [one_mul, exp_two_mul] at this
  nlinarith [Real.exp_pos v]

lemma integrableOn_exp_bound2 {F : ℝ → ℝ} (hm : Measurable F) {K a : ℝ}
    (hb : ∀ v, |F v| ≤ K * Real.exp (a * v)) {σ : ℝ} (hσ : a < σ) :
    IntegrableOn (fun v => F v * Real.exp (-(σ * v))) (Ioi 0) := by
  have hi := (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < σ - a)).const_mul K
  refine hi.mono' (hm.mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F v| * Real.exp (-(σ * v)) ≤ K * Real.exp (a * v) * Real.exp (-(σ * v)) :=
        mul_le_mul_of_nonneg_right (hb v) (Real.exp_pos _).le
    _ = K * Real.exp (-(σ - a) * v) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Integration by parts on `(0, ∞)` with exponential bounds. -/
lemma ibp_gen {u g : ℝ → ℝ} {K a σ : ℝ} (hσ : a < σ) (hu0 : u 0 = 0) (hc : Continuous u)
    (hgm : Measurable g) (hd : ∀ v, HasDerivWithinAt u (g v) (Ici v) v)
    (hub : ∀ v, |u v| ≤ K * Real.exp (a * v)) (hgb : ∀ v, |g v| ≤ K * Real.exp (a * v)) :
    ∫ v in Ioi (0:ℝ), g v * Real.exp (-(σ * v)) =
      σ * ∫ v in Ioi (0:ℝ), u v * Real.exp (-(σ * v)) := by
  have hg := integrableOn_exp_bound2 hgm hgb hσ
  have hU := integrableOn_exp_bound2 hc.measurable hub hσ
  set F' : ℝ → ℝ := fun v => g v * Real.exp (-(σ * v)) - σ * (u v * Real.exp (-(σ * v)))
  have hF' : IntegrableOn F' (Ioi 0) := hg.sub (hU.const_mul _)
  set w : ℝ → ℝ := fun v => u v * Real.exp (-(σ * v))
  have hderiv : ∀ v, HasDerivWithinAt w (F' v) (Ioi v) v := by
    intro v
    have h1 := (hd v).mono Ioi_subset_Ici_self
    have h2 : HasDerivAt (fun x => Real.exp (-(σ * x))) (Real.exp (-(σ * v)) * (-σ)) v := by
      have := ((hasDerivAt_id v).const_mul σ).neg.exp
      simpa using this
    refine (h1.mul h2.hasDerivWithinAt).congr_deriv ?_
    simp only [F']; ring
  have hw : Tendsto w atTop (𝓝 0) := by
    have hB0 : Tendsto (fun T : ℝ => K * Real.exp (-((σ - a) * T))) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ => -((σ - a) * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul K
    refine squeeze_zero_norm (fun T => ?_) hB0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |u T| * Real.exp (-(σ * T)) ≤ K * Real.exp (a * T) * Real.exp (-(σ * T)) :=
          mul_le_mul_of_nonneg_right (hub T) (Real.exp_pos _).le
      _ = K * Real.exp (-((σ - a) * T)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hF' tendsto_id
  have hlim' : Tendsto (fun T => ∫ v in (0:ℝ)..T, F' v) atTop (𝓝 0) := by
    refine hw.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (hc.mul (by fun_prop)).continuousOn (fun v _ => hderiv v)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hF'.mono_set Ioc_subset_Ioi_self))]
    simp [w, hu0]
  have h0 : ∫ v in Ioi (0:ℝ), F' v = 0 := tendsto_nhds_unique hlim hlim'
  rw [integral_sub hg (hU.const_mul _), integral_const_mul] at h0
  linarith

lemma ibp1 (hf : ∀ k, |f k| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    ∫ v in Ioi (0:ℝ), gF f v * Real.exp (-(σ * v)) =
      (σ + 1) * ∫ v in Ioi (0:ℝ), HF f v * Real.exp (-((σ + 1) * v)) := by
  have h := ibp_gen (u := HF f) (g := fun v => gF f v * Real.exp v) (K := 1) (a := 2)
    (σ := σ + 1) (by linarith) HF_zero (HF_continuous f)
    ((measurable_gF f).mul Real.measurable_exp) (HF_hasDerivWithinAt f) (HF_abs_le2 hf)
    (g_abs_le2 hf)
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma ibp2 (hf : ∀ k, |f k| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    ∫ v in Ioi (0:ℝ), HF f v * Real.exp (-((σ + 1) * v)) =
      (σ + 2) / 2 * ∫ v in Ioi (0:ℝ), H2 f v * Real.exp (-((σ + 2) * v)) := by
  have h := ibp_gen (u := H2 f) (g := fun v => 2 * HF f v * Real.exp v) (K := 2) (a := 3)
    (σ := σ + 2) (by linarith) H2_zero (H2_continuous f)
    ((measurable_const.mul (HF_continuous f).measurable).mul Real.measurable_exp)
    (H2_hasDerivWithinAt f) (H2_abs_le3 hf) (g2_abs_le3 hf)
  have h2 : ∫ v in Ioi (0:ℝ), 2 * HF f v * Real.exp v * Real.exp (-((σ + 2) * v)) =
      2 * ∫ v in Ioi (0:ℝ), HF f v * Real.exp (-((σ + 1) * v)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
  rw [h2] at h
  linarith

/-- **Order-two Riesz positivity.** -/
theorem re_pos_of_riesz2 (hf : ∀ k, |f k| ≤ 1) (hf1 : 0 < f 1) {B : ℝ}
    (hH : ∀ v, 0 ≤ H2 f v ∧ H2 f v ≤ B * Real.exp (2 * v))
    {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re})
    (hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (f n : ℂ)) σ) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ R x = r := by
  have hHn : ∀ v, 0 ≤ H2 f v := fun v => (hH v).1
  have hHb : ∀ v, |H2 f v| ≤ B * Real.exp (2 * v) := fun v => by
    rw [abs_of_nonneg (hH v).1]; exact (hH v).2
  have hint : ∀ σ : ℝ, 2 < σ → IntegrableOn (fun v => H2 f v * Real.exp (-(σ * v))) (Ioi 0) :=
    fun σ hσ => integrableOn_exp_bound2 (H2_continuous f).measurable hHb hσ
  have hopen : IsOpen {z : ℂ | 2 < z.re} := isOpen_lt continuous_const continuous_re
  have hLap : AnalyticOnNhd ℂ (Lap (H2 f) 0) {z : ℂ | 2 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_Lap hHn (H2_continuous f).measurable
      hint 0 hz).differentiableAt.differentiableWithinAt) hopen
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  set Φ : ℂ → ℂ := fun s => s * ((s + 1) * ((s + 2) / 2 * Lap (H2 f) 0 (s + 2)))
  have hΦ : AnalyticOnNhd ℂ Φ U := fun z hz => by
    have hz2 : 2 < (z + 2).re := by
      simp only [add_re]; have : 0 < z.re := hz; norm_num; linarith
    have hc : AnalyticAt ℂ (fun s : ℂ => Lap (H2 f) 0 (s + 2)) z :=
      (hLap (z + 2) hz2).comp (f := fun s : ℂ => s + 2) (analyticAt_id.add analyticAt_const)
    exact analyticAt_id.mul ((analyticAt_id.add analyticAt_const).mul
      (((analyticAt_id.add analyticAt_const).div_const).mul hc))
  have hreal : ∀ σ : ℝ, 1 < σ → R σ = Φ σ := by
    intro σ hσ
    rw [hRσ σ hσ, LSeries_eq_Lap hf (by simpa using hσ)]
    have h1 := Lap_real (gF f) 0 σ
    have h2 := Lap_real (H2 f) 0 (σ + 2)
    simp only [pow_zero, one_mul] at h1 h2
    simp only [Φ]
    push_cast at h2
    rw [h1, h2, ibp1 hf hσ, ibp2 hf hσ]
    push_cast; ring
  have hfr : ∃ᶠ z in 𝓝[≠] (2:ℂ), R z = Φ z := by
    set w : ℕ → ℂ := fun n => ((2 + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)
    have ht : Tendsto w atTop (𝓝[≠] (2:ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => (2:ℝ) + 1 / ((n:ℝ) + 1)) atTop (𝓝 2) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
        exact (Complex.continuous_ofReal.tendsto (2:ℝ)).comp h1
      · intro h
        have h0 := Set.mem_singleton_iff.1 h
        simp only [w] at h0
        have h' : (2:ℝ) + 1 / ((n:ℝ) + 1) = 2 := by exact_mod_cast h0
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    exact hreal _ (by have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
                      linarith)
  have h2U : (2:ℂ) ∈ U := by simp [U]
  have heq := hR.eqOn_of_preconnected_of_frequently_eq hΦ
    (convex_halfSpace_re_gt 0).isPreconnected h2U hfr
  have hxU : (x : ℂ) ∈ U := by simp [U, hx]
  rw [heq hxU]
  simp only [Φ]
  have hL := Lap_real (H2 f) 0 (x + 2)
  simp only [pow_zero, one_mul] at hL
  push_cast at hL
  rw [hL]
  set I := ∫ v in Ioi (0:ℝ), H2 f v * Real.exp (-((x + 2) * v))
  refine ⟨x * ((x + 1) * ((x + 2) / 2 * I)), ?_, by push_cast; ring⟩
  refine mul_pos hx (mul_pos (by linarith) (mul_pos (by linarith) ?_))
  have hi := hint (x + 2) (by linarith)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun v => H2 f v * Real.exp (-((x + 2) * v)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ =>
      (mul_nonneg (hHn v) (Real.exp_pos _).le : 0 ≤ H2 f v * Real.exp (-((x + 2) * v))))) hi).2 ?_
  have hsub : Ioo 0 (Real.log 2) ⊆
      Function.support (fun v => H2 f v * Real.exp (-((x + 2) * v))) ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, hv.1⟩
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1.le
    have h2 : Real.exp v < 2 := by
      have := Real.exp_lt_exp.2 hv.2; rwa [Real.exp_log two_pos] at this
    have hfl : ⌊Real.exp v⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
    have hpos : 0 < Real.exp v - 1 := by linarith [Real.add_one_lt_exp hv.1.ne', hv.1]
    simp only [Function.mem_support, H2, hfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    exact mul_ne_zero (mul_ne_zero hf1.ne' (pow_ne_zero 2 hpos.ne')) (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)

/-- **Rotated order-two criterion.** -/
theorem LFunction_ne_zero_of_rot_riesz2 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) (hw1 : 0 < w.re) {B : ℝ}
    (hH : ∀ v, 0 ≤ H2 (fun k => (w * χ k).re) v ∧
      H2 (fun k => (w * χ k).re) v ≤ B * Real.exp (2 * v))
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  set R : ℂ → ℂ := fun s =>
    (w * LFunction χ s + (starRingEnd ℂ) (w * LFunction χ ((starRingEnd ℂ) s))) / 2
  have hd : Differentiable ℂ R := by
    intro z
    have h1 := (differentiable_LFunction hχ z).const_mul w
    have h2 : DifferentiableAt ℂ
        (starRingEnd ℂ ∘ (fun s => w * LFunction χ s) ∘ starRingEnd ℂ) z :=
      differentiableAt_conj_conj_iff.mpr ((differentiable_LFunction hχ _).const_mul w)
    exact (h1.add h2).div_const 2
  have hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re} :=
    hd.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re)
  have hf : ∀ k : ℕ, |(w * χ k).re| ≤ 1 := fun k =>
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul]; exact mul_le_one₀ hw (norm_nonneg _) (DirichletCharacter.norm_le_one χ _))
  have hf1 : 0 < (fun k : ℕ => (w * χ k).re) 1 := by simpa using hw1
  have hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (((w * χ n).re : ℝ) : ℂ)) σ := by
    intro σ hσ
    rw [LSeries_rot_eq χ w hσ, ← LFunction_eq_LSeries χ (by simpa using hσ)]
    simp only [R, Complex.conj_ofReal]
  obtain ⟨r, hr, hRx⟩ := re_pos_of_riesz2 hf hf1 hH hR hRσ hx
  intro h0
  have : R x = 0 := by
    simp only [R, Complex.conj_ofReal, h0, mul_zero, map_zero, add_zero, zero_div]
  rw [this] at hRx
  exact hr.ne' (by exact_mod_cast hRx.symm)

/-! ### Moments at integers -/

variable (f)

/-- First moment. -/
def S1 (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, f k * ((n : ℝ) - k)

/-- Second moment. -/
def S2 (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, f k * ((n : ℝ) - k) ^ 2

lemma S2_succ (n : ℕ) : S2 f (n + 1) = S2 f n + 2 * S1 f n + AF f n := by
  unfold S2 S1 AF
  rw [Finset.sum_Icc_succ_top (by omega),
    show ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 0 from sub_self _, zero_pow two_ne_zero,
    mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

lemma H2_formula (v : ℝ) : H2 f v = S2 f ⌊Real.exp v⌋₊ +
    2 * (Real.exp v - ⌊Real.exp v⌋₊) * S1 f ⌊Real.exp v⌋₊ +
    (Real.exp v - ⌊Real.exp v⌋₊) ^ 2 * AF f ⌊Real.exp v⌋₊ := by
  unfold H2 S2 S1 AF
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {f}

lemma S2_table (TA TC TD E : ℕ → V4) (c1 G : V4)
    (hS0 : ∀ n, AF f n = ev (TA (n % 64)))
    (hS1 : ∀ n, S1 f n = ev (TC (n % 64)) + (n / 64 : ℕ) * ev c1) (hD0 : TD 0 = 0)
    (hDs : ∀ r < 64, TD ((r + 1) % 64) + (if r = 63 then E ((r + 1) % 64) + G else 0) =
        TD r + TC r + TC r + TA r ∧
      E ((r + 1) % 64) + (if r = 63 then G + G else 0) = E r + c1 + c1) (n : ℕ) :
    S2 f n = ev (TD (n % 64)) + (n / 64 : ℕ) * ev (E (n % 64)) +
      ((n / 64 : ℕ) : ℝ) ^ 2 * ev G := by
  induction n with
  | zero => simp [S2, hD0, ev_zero]
  | succ n ih =>
    rw [S2_succ, ih, hS1, hS0]
    obtain ⟨h1, h2⟩ := hDs (n % 64) (Nat.mod_lt _ (by norm_num))
    rw [show (n + 1) % 64 = (n % 64 + 1) % 64 by omega]
    by_cases h63 : n % 64 = 63
    · rw [if_pos h63] at h1 h2
      have e1 := congrArg ev h1
      have e2 := congrArg ev h2
      simp only [ev_add] at e1 e2
      rw [show (n + 1) / 64 = n / 64 + 1 by omega]
      push_cast
      linear_combination -(e1 + ((n / 64 : ℕ) : ℝ) * e2)
    · rw [if_neg h63] at h1 h2
      have e1 := congrArg ev h1
      have e2 := congrArg ev h2
      simp only [ev_add, add_zero] at e1 e2
      rw [show (n + 1) / 64 = n / 64 by omega]
      linear_combination -(e1 + ((n / 64 : ℕ) : ℝ) * e2)

lemma quad_bounds {M : ℤ} {X Y Z : V4} (hX : pos4 X ∧ nrm X ≤ M) (hY : pos4 Y ∧ nrm Y ≤ M)
    (hZ : pos4 Z ∧ nrm Z ≤ M) {q n : ℝ} (hq : 0 ≤ q) (hqn : q ≤ n) :
    0 ≤ ev X + q * ev Y + q ^ 2 * ev Z ∧ ev X + q * ev Y + q ^ 2 * ev Z ≤ M * (n + 1) ^ 2 := by
  have hx := ev_nonneg hX.1
  have hy := ev_nonneg hY.1
  have hz := ev_nonneg hZ.1
  have hx' : ev X ≤ M := (ev_le X).trans (by exact_mod_cast hX.2)
  have hy' : ev Y ≤ M := (ev_le Y).trans (by exact_mod_cast hY.2)
  have hz' : ev Z ≤ M := (ev_le Z).trans (by exact_mod_cast hZ.2)
  have hM : (0 : ℝ) ≤ M := hx.trans hx'
  constructor
  · positivity
  · have e1 := mul_le_mul_of_nonneg_left hy' hq
    have e2 := mul_le_mul_of_nonneg_left hz' (sq_nonneg q)
    have e3 : q + q ^ 2 ≤ 2 * n + n ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e3 hM]

lemma H2_bounds_of_tables (TA TC TD E : ℕ → V4) (c1 G : V4) (M : ℤ)
    (hS0 : ∀ n, AF f n = ev (TA (n % 64)))
    (hS1 : ∀ n, S1 f n = ev (TC (n % 64)) + (n / 64 : ℕ) * ev c1)
    (hS2 : ∀ n, S2 f n = ev (TD (n % 64)) + (n / 64 : ℕ) * ev (E (n % 64)) +
      ((n / 64 : ℕ) : ℝ) ^ 2 * ev G)
    (hpos : ∀ r < 64, (pos4 (TD r) ∧ nrm (TD r) ≤ M) ∧ (pos4 (E r) ∧ nrm (E r) ≤ M) ∧
      (pos4 (TD r + TC r) ∧ nrm (TD r + TC r) ≤ M) ∧ (pos4 (E r + c1) ∧ nrm (E r + c1) ≤ M))
    (hG : pos4 G ∧ nrm G ≤ M) (v : ℝ) :
    0 ≤ H2 f v ∧ H2 f v ≤ 9 * M * Real.exp (2 * v) := by
  have ha : ∀ n : ℕ, 0 ≤ S2 f n ∧ S2 f n ≤ M * ((n : ℝ) + 1) ^ 2 := fun n => by
    obtain ⟨h1, h2, -, -⟩ := hpos (n % 64) (Nat.mod_lt _ (by norm_num))
    rw [hS2]
    exact quad_bounds h1 h2 hG (Nat.cast_nonneg _) (by exact_mod_cast Nat.div_le_self n 64)
  have hb : ∀ n : ℕ, 0 ≤ S2 f n + S1 f n ∧ S2 f n + S1 f n ≤ M * ((n : ℝ) + 1) ^ 2 := fun n => by
    obtain ⟨-, -, h3, h4⟩ := hpos (n % 64) (Nat.mod_lt _ (by norm_num))
    have := quad_bounds h3 h4 hG (Nat.cast_nonneg (n / 64))
      (by exact_mod_cast Nat.div_le_self n 64 : ((n / 64 : ℕ) : ℝ) ≤ n)
    rw [hS2, hS1]
    simp only [ev_add] at this
    constructor <;> nlinarith [this.1, this.2]
  have hM0 : (0 : ℝ) ≤ M := (ev_nonneg hG.1).trans ((ev_le G).trans (by exact_mod_cast hG.2))
  set n := ⌊Real.exp v⌋₊ with hn
  set θ := Real.exp v - n with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le (Real.exp_pos v).le]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one (Real.exp v)]
  rw [H2_formula]
  rcases Nat.eq_zero_or_pos n with hn0 | hnp
  · have : S2 f n = 0 ∧ S1 f n = 0 ∧ AF f n = 0 := by rw [hn0]; simp [S2, S1, AF]
    rw [this.1, this.2.1, this.2.2]
    simp only [mul_zero, add_zero, le_refl, true_and]
    positivity
  obtain ⟨a0, a1⟩ := ha n
  obtain ⟨b0, b1⟩ := hb n
  obtain ⟨c0, c1'⟩ := ha (n + 1)
  rw [S2_succ] at c0 c1'
  push_cast at c1'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnp
  have hnx : (n : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  have hbig : M * ((n : ℝ) + 1 + 1) ^ 2 ≤ 9 * M * Real.exp (2 * v) := by
    rw [exp_two_mul]
    have : ((n : ℝ) + 1 + 1) ^ 2 ≤ 9 * (Real.exp v * Real.exp v) := by nlinarith
    nlinarith
  have hbern : S2 f n + 2 * θ * S1 f n + θ ^ 2 * AF f n =
      S2 f n * (1 - θ) ^ 2 + 2 * (S2 f n + S1 f n) * θ * (1 - θ) +
        (S2 f n + 2 * S1 f n + AF f n) * θ ^ 2 := by ring
  rw [hbern]
  have p1 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
  have p2 : 0 ≤ θ * (1 - θ) := mul_nonneg hθ0 (by linarith)
  have p3 : 0 ≤ θ ^ 2 := sq_nonneg _
  have hU : M * ((n : ℝ) + 1) ^ 2 ≤ M * ((n : ℝ) + 1 + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hM0
  constructor
  · positivity
  · have hsum : (1 - θ) ^ 2 + 2 * (θ * (1 - θ)) + θ ^ 2 = 1 := by ring
    nlinarith [mul_le_mul_of_nonneg_right a1 p1, mul_le_mul_of_nonneg_right b1 p2,
      mul_le_mul_of_nonneg_right c1' p3, mul_le_mul_of_nonneg_right hU p1,
      mul_le_mul_of_nonneg_right hU p2]

/-! ### The pair mod 64 -/

/-- Table `pA` for the pair. -/
def pA (r : ℕ) : V4 := [(0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (1, -1, 0, 0), (1, -1, 0, 0), (1, -1, 0, -1), (1, -1, 0, -1), (1, -1, -1, -1), (1, -1, -1, -1), (1, -1, 0, -1), (1, -1, 0, -1), (1, 0, 0, -1), (1, 0, 0, -1), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -3), (1, 0, 0, -3), (1, 1, 0, -3), (1, 1, 0, -3), (1, 1, 1, -3), (1, 1, 1, -3), (1, 1, 0, -3), (1, 1, 0, -3), (1, 1, 0, -4), (1, 1, 0, -4), (1, 0, 0, -4), (1, 0, 0, -4), (2, 0, 0, -4), (2, 0, 0, -4), (1, 0, 0, -4), (1, 0, 0, -4), (1, 1, 0, -4), (1, 1, 0, -4), (1, 1, 0, -3), (1, 1, 0, -3), (1, 1, 1, -3), (1, 1, 1, -3), (1, 1, 0, -3), (1, 1, 0, -3), (1, 0, 0, -3), (1, 0, 0, -3), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -2), (1, 0, 0, -1), (1, 0, 0, -1), (1, -1, 0, -1), (1, -1, 0, -1), (1, -1, -1, -1), (1, -1, -1, -1), (1, -1, 0, -1), (1, -1, 0, -1), (1, -1, 0, 0), (1, -1, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (0, 0, 0, 0)].getD r 0

/-- Table `pC` for the pair. -/
def pC (r : ℕ) : V4 := [(0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (2, 0, 0, 0), (3, -1, 0, 0), (4, -2, 0, 0), (5, -3, 0, -1), (6, -4, 0, -2), (7, -5, -1, -3), (8, -6, -2, -4), (9, -7, -2, -5), (10, -8, -2, -6), (11, -8, -2, -7), (12, -8, -2, -8), (13, -8, -2, -10), (14, -8, -2, -12), (15, -8, -2, -14), (16, -8, -2, -16), (17, -8, -2, -18), (18, -8, -2, -20), (19, -8, -2, -23), (20, -8, -2, -26), (21, -7, -2, -29), (22, -6, -2, -32), (23, -5, -1, -35), (24, -4, 0, -38), (25, -3, 0, -41), (26, -2, 0, -44), (27, -1, 0, -48), (28, 0, 0, -52), (29, 0, 0, -56), (30, 0, 0, -60), (32, 0, 0, -64), (34, 0, 0, -68), (35, 0, 0, -72), (36, 0, 0, -76), (37, 1, 0, -80), (38, 2, 0, -84), (39, 3, 0, -87), (40, 4, 0, -90), (41, 5, 1, -93), (42, 6, 2, -96), (43, 7, 2, -99), (44, 8, 2, -102), (45, 8, 2, -105), (46, 8, 2, -108), (47, 8, 2, -110), (48, 8, 2, -112), (49, 8, 2, -114), (50, 8, 2, -116), (51, 8, 2, -118), (52, 8, 2, -120), (53, 8, 2, -121), (54, 8, 2, -122), (55, 7, 2, -123), (56, 6, 2, -124), (57, 5, 1, -125), (58, 4, 0, -126), (59, 3, 0, -127), (60, 2, 0, -128), (61, 1, 0, -128), (62, 0, 0, -128), (63, 0, 0, -128), (64, 0, 0, -128)].getD r 0

/-- Table `pD` for the pair. -/
def pD (r : ℕ) : V4 := [(0, 0, 0, 0), (0, 0, 0, 0), (1, 0, 0, 0), (4, 0, 0, 0), (9, -1, 0, 0), (16, -4, 0, 0), (25, -9, 0, -1), (36, -16, 0, -4), (49, -25, -1, -9), (64, -36, -4, -16), (81, -49, -8, -25), (100, -64, -12, -36), (121, -80, -16, -49), (144, -96, -20, -64), (169, -112, -24, -82), (196, -128, -28, -104), (225, -144, -32, -130), (256, -160, -36, -160), (289, -176, -40, -194), (324, -192, -44, -232), (361, -208, -48, -275), (400, -224, -52, -324), (441, -239, -56, -379), (484, -252, -60, -440), (529, -263, -63, -507), (576, -272, -64, -580), (625, -279, -64, -659), (676, -284, -64, -744), (729, -287, -64, -836), (784, -288, -64, -936), (841, -288, -64, -1044), (900, -288, -64, -1160), (962, -288, -64, -1284), (1028, -288, -64, -1416), (1097, -288, -64, -1556), (1168, -288, -64, -1704), (1241, -287, -64, -1860), (1316, -284, -64, -2024), (1393, -279, -64, -2195), (1472, -272, -64, -2372), (1553, -263, -63, -2555), (1636, -252, -60, -2744), (1721, -239, -56, -2939), (1808, -224, -52, -3140), (1897, -208, -48, -3347), (1988, -192, -44, -3560), (2081, -176, -40, -3778), (2176, -160, -36, -4000), (2273, -144, -32, -4226), (2372, -128, -28, -4456), (2473, -112, -24, -4690), (2576, -96, -20, -4928), (2681, -80, -16, -5169), (2788, -64, -12, -5412), (2897, -49, -8, -5657), (3008, -36, -4, -5904), (3121, -25, -1, -6153), (3236, -16, 0, -6404), (3353, -9, 0, -6657), (3472, -4, 0, -6912), (3593, -1, 0, -7168), (3716, 0, 0, -7424), (3841, 0, 0, -7680), (3968, 0, 0, -7936)].getD r 0

/-- Table `pE` for the pair. -/
def pE (r : ℕ) : V4 := [(0, 0, 0, 0), (128, 0, 0, -256), (256, 0, 0, -512), (384, 0, 0, -768), (512, 0, 0, -1024), (640, 0, 0, -1280), (768, 0, 0, -1536), (896, 0, 0, -1792), (1024, 0, 0, -2048), (1152, 0, 0, -2304), (1280, 0, 0, -2560), (1408, 0, 0, -2816), (1536, 0, 0, -3072), (1664, 0, 0, -3328), (1792, 0, 0, -3584), (1920, 0, 0, -3840), (2048, 0, 0, -4096), (2176, 0, 0, -4352), (2304, 0, 0, -4608), (2432, 0, 0, -4864), (2560, 0, 0, -5120), (2688, 0, 0, -5376), (2816, 0, 0, -5632), (2944, 0, 0, -5888), (3072, 0, 0, -6144), (3200, 0, 0, -6400), (3328, 0, 0, -6656), (3456, 0, 0, -6912), (3584, 0, 0, -7168), (3712, 0, 0, -7424), (3840, 0, 0, -7680), (3968, 0, 0, -7936), (4096, 0, 0, -8192), (4224, 0, 0, -8448), (4352, 0, 0, -8704), (4480, 0, 0, -8960), (4608, 0, 0, -9216), (4736, 0, 0, -9472), (4864, 0, 0, -9728), (4992, 0, 0, -9984), (5120, 0, 0, -10240), (5248, 0, 0, -10496), (5376, 0, 0, -10752), (5504, 0, 0, -11008), (5632, 0, 0, -11264), (5760, 0, 0, -11520), (5888, 0, 0, -11776), (6016, 0, 0, -12032), (6144, 0, 0, -12288), (6272, 0, 0, -12544), (6400, 0, 0, -12800), (6528, 0, 0, -13056), (6656, 0, 0, -13312), (6784, 0, 0, -13568), (6912, 0, 0, -13824), (7040, 0, 0, -14080), (7168, 0, 0, -14336), (7296, 0, 0, -14592), (7424, 0, 0, -14848), (7552, 0, 0, -15104), (7680, 0, 0, -15360), (7808, 0, 0, -15616), (7936, 0, 0, -15872), (8064, 0, 0, -16128)].getD r 0

theorem close_pair (χ : DirichletCharacter ℂ 64) (hχ : χ ≠ 1) {j : ℕ}
    (he : χ 63 = ζ16 ^ (8 * 1)) (hu : χ 5 = ζ16 ^ j)
    (hA0 : pA 0 = 0) (hAs : ∀ r < 64, pA ((r + 1) % 64) = pA r + Zeta16.Pf 1 j 0 ((r + 1) % 64))
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  have hS0 := AF_of_table4 (f := fun k => (ζ16 ^ 0 * χ k).re) (Zeta16.Pf 1 j 0) pA
    (fun k => Zeta16.hf χ he hu 0 k) hA0 hAs
  have hC0 : pC 0 = 0 := by decide +kernel
  have hCs : ∀ r < 64, pC ((r + 1) % 64) + (if r = 63 then ((64, 0, 0, -128)) else 0) = pC r + pA r := by
    decide +kernel
  have hS1 : ∀ n, S1 (fun k => (ζ16 ^ 0 * χ k).re) n =
      ev (pC (n % 64)) + (n / 64 : ℕ) * ev ((64, 0, 0, -128)) := fun n => by
    rw [S1, AegisOmega.Rotate.sum_weight, ← Zeta16.sum_table4 pA pC _ hC0 hCs n]
    exact Finset.sum_congr rfl fun m _ => hS0 m
  have hD0 : pD 0 = 0 := by decide +kernel
  have hDs : ∀ r < 64, pD ((r + 1) % 64) + (if r = 63 then pE ((r + 1) % 64) + ((4096, 0, 0, -8192)) else 0) =
        pD r + pC r + pC r + pA r ∧
      pE ((r + 1) % 64) + (if r = 63 then ((4096, 0, 0, -8192)) + ((4096, 0, 0, -8192)) else 0) = pE r + ((64, 0, 0, -128)) + ((64, 0, 0, -128)) := by
    decide +kernel
  have hpos : ∀ r < 64, (pos4 (pD r) ∧ nrm (pD r) ≤ 24384) ∧ (pos4 (pE r) ∧ nrm (pE r) ≤ 24384) ∧
      (pos4 (pD r + pC r) ∧ nrm (pD r + pC r) ≤ 24384) ∧
      (pos4 (pE r + ((64, 0, 0, -128))) ∧ nrm (pE r + ((64, 0, 0, -128))) ≤ 24384) := by decide +kernel
  have hG : pos4 ((4096, 0, 0, -8192)) ∧ nrm ((4096, 0, 0, -8192)) ≤ 24384 := by decide +kernel
  exact LFunction_ne_zero_of_rot_riesz2 χ hχ (ζ16 ^ 0) (by simp) (by simp)
    (H2_bounds_of_tables pA pC pD pE _ _ _ hS0 hS1
      (S2_table pA pC pD pE _ _ hS0 hS1 hD0 hDs) hpos hG) hx

/-- **ZL-23.** The pair left open by ZL-22. -/
theorem LFunction_pair_ne_zero (χ : DirichletCharacter ℂ 64) (hχ : χ ≠ 1)
    (hpair : χ 63 = -1 ∧ (χ 5 = ζ16 ^ 5 ∨ χ 5 = ζ16 ^ 11)) {x : ℝ} (hx : 0 < x) :
    LFunction χ x ≠ 0 := by
  have he : χ 63 = ζ16 ^ (8 * 1) := by rw [mul_one, ζ16_pow8]; exact hpair.1
  rcases hpair.2 with hu | hu
  · exact close_pair χ hχ he hu (by decide +kernel) (by decide +kernel) hx
  · exact close_pair χ hχ he hu (by decide +kernel) (by decide +kernel) hx

/-- **ZL-23.** Every nontrivial Dirichlet character mod 64 has no real zero `x > 0`. -/
theorem LFunction_mod64_ne_zero (χ : DirichletCharacter ℂ 64) (hχ : χ ≠ 1) {x : ℝ}
    (hx : 0 < x) : LFunction χ x ≠ 0 := by
  by_cases h : χ 63 = -1 ∧ (χ 5 = ζ16 ^ 5 ∨ χ 5 = ζ16 ^ 11)
  · exact LFunction_pair_ne_zero χ hχ h hx
  · exact LFunction_mod64_ne_zero_of_not_pair χ hχ h hx

end

end AegisOmega.OrderTwo
