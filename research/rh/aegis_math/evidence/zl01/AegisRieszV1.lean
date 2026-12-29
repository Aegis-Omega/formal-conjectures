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

import AegisHexagramV1

/-!
# ZL-18: Riesz means of order one exclude real zeros, including for even characters

For a real Dirichlet character `χ` put `a k = χ(k)`, `A(n) = ∑_{k ≤ n} a k` and the Riesz mean of
order one `H(v) = ∑_{k ≤ e^v} a k (e^v − k)`, i.e. `∑_{n ≤ t} χ(n)(t − n)` at `t = e^v`. If the
Cesàro sums `∑_{m < n} A(m)` lie in `[0, B]`, then `0 ≤ H ≤ B`, `H` is continuous with right
derivative `g(v) e^v` (ZL-12a's `g`), and one more integration by parts gives, for real `σ > 0`,
`∫ g e^{-σv} = (σ+1) ∫ H e^{-(σ+1)v}`. Hence `L(s, χ) = s (s+1) Lap H (s+1)` on `Re s > 0` and
`L(x, χ) ≠ 0` for every real `x > 0` (`LFunction_ofReal_ne_zero_riesz`).

Unlike ZL-12a this does not need nonnegative partial sums, so it is not blocked by the parity
obstruction of ZL-15. Instance: the even character `χ₈` (hexagram mask 6 of ZL-17), whose
Cesàro sums are periodic with values `0,1,2,2,2,1,0,0` (`L_chi8_ne_zero`). Real points only;
RH is not proved.
-/

namespace AegisOmega.Riesz
open Complex Set MeasureTheory Filter Topology DirichletCharacter
open AegisOmega.IntegralLandau AegisOmega.RealZeroFree
noncomputable section

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Real values. -/
def a (k : ℕ) : ℝ := (χ k).re

/-- Partial sums. -/
def A (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, a χ k

/-- Riesz mean of order one at `t = e^v`. -/
def H (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a χ k * (Real.exp v - k)

/-- A continuous form of `H`, valid while `⌊e^v⌋ ≤ M`. -/
def K (M : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 M, a χ k * max (Real.exp v - k) 0

omit [NeZero N] in
lemma g_eq (v : ℝ) : g χ v = A χ ⌊Real.exp v⌋₊ := rfl

omit [NeZero N] in
lemma H_eq_K {M : ℕ} {w : ℝ} (hw : ⌊Real.exp w⌋₊ ≤ M) : H χ w = K χ M w := by
  unfold H K
  calc _ = ∑ k ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, a χ k * max (Real.exp w - k) 0 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : (k : ℝ) ≤ Real.exp w :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.1 hk).2) (Nat.floor_le (Real.exp_pos w).le)
        rw [max_eq_left (by linarith)]
    _ = _ := by
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right hw) fun k hk hk' => ?_
        have hlt : ⌊Real.exp w⌋₊ < k := by
          by_contra h; exact hk' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hk).1, by omega⟩)
        have : Real.exp w < k := (Nat.floor_lt (Real.exp_pos w).le).1 hlt
        rw [max_eq_right (by linarith), mul_zero]

omit [NeZero N] in
lemma K_continuous (M : ℕ) : Continuous (K χ M) := by
  unfold K
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul ((Real.continuous_exp.sub continuous_const).max continuous_const)

omit [NeZero N] in
lemma nhds_floor (v : ℝ) :
    {w : ℝ | Real.exp w < ⌊Real.exp v⌋₊ + 1} ∈ 𝓝 v :=
  (isOpen_lt Real.continuous_exp continuous_const).mem_nhds
    (by rw [Set.mem_setOf_eq]; exact Nat.lt_floor_add_one _)

omit [NeZero N] in
lemma floor_le_of_mem {v w : ℝ} (hw : Real.exp w < ⌊Real.exp v⌋₊ + 1) :
    ⌊Real.exp w⌋₊ ≤ ⌊Real.exp v⌋₊ := by
  have : ⌊Real.exp w⌋₊ < ⌊Real.exp v⌋₊ + 1 :=
    (Nat.floor_lt (Real.exp_pos w).le).2 (by push_cast; exact hw)
  omega

omit [NeZero N] in
lemma H_continuous : Continuous (H χ) := continuous_iff_continuousAt.2 fun v =>
  (K_continuous χ ⌊Real.exp v⌋₊).continuousAt.congr
    (Filter.eventually_of_mem (nhds_floor v) fun w hw => (H_eq_K χ (floor_le_of_mem hw)).symm)

omit [NeZero N] in
lemma H_hasDerivWithinAt (v : ℝ) :
    HasDerivWithinAt (H χ) (g χ v * Real.exp v) (Ici v) v := by
  set n := ⌊Real.exp v⌋₊ with hn
  have hL : HasDerivAt (fun w => ∑ k ∈ Finset.Icc 1 n, a χ k * (Real.exp w - k))
      (g χ v * Real.exp v) v := by
    have he : g χ v * Real.exp v = ∑ k ∈ Finset.Icc 1 n, a χ k * Real.exp v := by
      rw [g_eq, A, Finset.sum_mul]
    rw [he]
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 n)
      (A := fun k w => a χ k * (Real.exp w - k)) (A' := fun k => a χ k * Real.exp v)
      (x := v) fun k _ => ((Real.hasDerivAt_exp v).sub_const _).const_mul _
  have hev : H χ =ᶠ[𝓝[≥] v] fun w => ∑ k ∈ Finset.Icc 1 n, a χ k * (Real.exp w - k) := by
    filter_upwards [nhdsWithin_le_nhds (nhds_floor v), self_mem_nhdsWithin] with w hw hwv
    have hfl : ⌊Real.exp w⌋₊ = n := by
      refine le_antisymm (floor_le_of_mem hw) (Nat.floor_le_floor ?_)
      exact Real.exp_le_exp.2 hwv
    simp only [H, hfl]
  exact hL.hasDerivWithinAt.congr_of_eventuallyEq hev rfl

omit [NeZero N] in
lemma sum_weight (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, a χ k * ((n : ℝ) - k) = ∑ m ∈ Finset.range n, A χ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ← ih, A]
    push_cast
    rw [sub_self, mul_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

omit [NeZero N] in
lemma H_formula (v : ℝ) : H χ v = ∑ m ∈ Finset.range ⌊Real.exp v⌋₊, A χ m +
    (Real.exp v - ⌊Real.exp v⌋₊) * A χ ⌊Real.exp v⌋₊ := by
  unfold H
  rw [← sum_weight, A, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {χ}

omit [NeZero N] in
lemma H_bounds {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, A χ m ∧
    ∑ m ∈ Finset.range n, A χ m ≤ B) (v : ℝ) : 0 ≤ H χ v ∧ H χ v ≤ B := by
  set n := ⌊Real.exp v⌋₊
  set θ := Real.exp v - n with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le (Real.exp_pos v).le]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one (Real.exp v)]
  have h0 := hC n
  have h1 := hC (n + 1)
  rw [Finset.sum_range_succ] at h1
  have hH : H χ v = (1 - θ) * ∑ m ∈ Finset.range n, A χ m +
      θ * (∑ m ∈ Finset.range n, A χ m + A χ n) := by rw [H_formula]; ring
  rw [hH]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) h0.1) (mul_nonneg hθ0 h1.1)
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 (by linarith : (0:ℝ) ≤ 1 - θ),
      mul_le_mul_of_nonneg_left h1.2 hθ0]

omit [NeZero N] in
lemma H_abs_le {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, A χ m ∧
    ∑ m ∈ Finset.range n, A χ m ≤ B) (v : ℝ) : |H χ v| ≤ B := by
  have h := H_bounds hC v
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

omit [NeZero N] in
lemma A_abs_le {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, A χ m ∧
    ∑ m ∈ Finset.range n, A χ m ≤ B) (n : ℕ) : |A χ n| ≤ B := by
  have h0 := hC n
  have h1 := hC (n + 1)
  rw [Finset.sum_range_succ] at h1
  rw [abs_le]; constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma integrableOn_of_abs_le {f : ℝ → ℝ} (hm : Measurable f) {B : ℝ} (hb : ∀ v, |f v| ≤ B)
    {σ : ℝ} (hσ : 0 < σ) : IntegrableOn (fun v => f v * Real.exp (-(σ * v))) (Ioi 0) := by
  have hi := (exp_neg_integrableOn_Ioi 0 hσ).const_mul B
  refine hi.mono' (hm.mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← neg_mul]
  exact mul_le_mul_of_nonneg_right (hb v) (Real.exp_pos _).le

omit [NeZero N] in
lemma H_zero : H χ 0 = 0 := by
  simp [H]

omit [NeZero N] in
/-- Integration by parts on `(0, ∞)`. -/
lemma ibp {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, A χ m ∧
    ∑ m ∈ Finset.range n, A χ m ≤ B) {σ : ℝ} (hσ : 0 < σ) :
    ∫ v in Ioi (0:ℝ), g χ v * Real.exp (-(σ * v)) =
      (σ + 1) * ∫ v in Ioi (0:ℝ), H χ v * Real.exp (-((σ + 1) * v)) := by
  have hg := integrableOn_of_abs_le (measurable_g χ)
    (fun v => by rw [g_eq]; exact A_abs_le hC _) hσ
  have hH := integrableOn_of_abs_le (H_continuous χ).measurable (H_abs_le hC)
    (by linarith : 0 < σ + 1)
  set F' : ℝ → ℝ := fun v => g χ v * Real.exp (-(σ * v)) -
    (σ + 1) * (H χ v * Real.exp (-((σ + 1) * v)))
  have hF' : IntegrableOn F' (Ioi 0) := hg.sub (hH.const_mul _)
  set u : ℝ → ℝ := fun v => H χ v * Real.exp (-((σ + 1) * v))
  have hderiv : ∀ v, HasDerivWithinAt u (F' v) (Ioi v) v := by
    intro v
    have h1 := (H_hasDerivWithinAt χ v).mono Ioi_subset_Ici_self
    have h2 : HasDerivAt (fun w => Real.exp (-((σ + 1) * w)))
        (Real.exp (-((σ + 1) * v)) * (-(σ + 1))) v := by
      have := ((hasDerivAt_id v).const_mul (σ + 1)).neg.exp
      simpa using this
    refine (h1.mul h2.hasDerivWithinAt).congr_deriv ?_
    have he : Real.exp v * Real.exp (-((σ + 1) * v)) = Real.exp (-(σ * v)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [F']
    linear_combination g χ v * he
  have hu : Tendsto u atTop (𝓝 0) := by
    have hB0 : Tendsto (fun T : ℝ => B * Real.exp (-((σ + 1) * T))) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ => -((σ + 1) * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul B
    refine squeeze_zero_norm (fun T => ?_) hB0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (H_abs_le hC T) (Real.exp_pos _).le
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hF' tendsto_id
  have hlim' : Tendsto (fun T => ∫ v in (0:ℝ)..T, F' v) atTop (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (H_continuous χ |>.mul (by fun_prop)).continuousOn (fun v _ => hderiv v)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hF'.mono_set Ioc_subset_Ioi_self))]
    simp [u, H_zero]
  have h0 : ∫ v in Ioi (0:ℝ), F' v = 0 := tendsto_nhds_unique hlim hlim'
  rw [integral_sub hg (hH.const_mul _), integral_const_mul] at h0
  linarith

/-- **ZL-18.** Nonnegative bounded Cesàro sums of a real character: `L(x, χ) ≠ 0` for all real
`x > 0`. -/
theorem LFunction_ofReal_ne_zero_riesz (hχ : χ ≠ 1) (him : ∀ n : ℕ, (χ n).im = 0) {B : ℝ}
    (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, A χ m ∧ ∑ m ∈ Finset.range n, A χ m ≤ B)
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  have hHn : ∀ v, 0 ≤ H χ v := fun v => (H_bounds hC v).1
  have hHabs : ∀ v, |H χ v| ≤ B := H_abs_le hC
  have hint : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun v => H χ v * Real.exp (-(σ * v))) (Ioi 0) :=
    fun σ hσ => integrableOn_of_abs_le (H_continuous χ).measurable hHabs hσ
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hLap : AnalyticOnNhd ℂ (Lap (H χ) 0) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_Lap hHn (H_continuous χ).measurable
      hint 0 hz).differentiableAt.differentiableWithinAt) hopen
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  set Φ : ℂ → ℂ := fun s => s * ((s + 1) * Lap (H χ) 0 (s + 1))
  have hΦ : AnalyticOnNhd ℂ Φ U := fun z hz => by
    have hz1 : 0 < (z + 1).re := by simp only [add_re, one_re]; exact add_pos hz one_pos
    have hc : AnalyticAt ℂ (fun s : ℂ => Lap (H χ) 0 (s + 1)) z :=
      (hLap (z + 1) hz1).comp (f := fun s : ℂ => s + 1) (analyticAt_id.add analyticAt_const)
    exact analyticAt_id.mul ((analyticAt_id.add analyticAt_const).mul hc)
  have hf : AnalyticOnNhd ℂ (LFunction χ) U := fun z _ =>
    (differentiable_LFunction hχ).analyticAt z
  have hreal : ∀ σ : ℝ, 1 < σ → LFunction χ σ = Φ σ := by
    intro σ hσ
    rw [LFunction_eq_Lap him (by simpa using hσ)]
    have h1 := Lap_real (g χ) 0 σ
    have h2 := Lap_real (H χ) 0 (σ + 1)
    simp only [pow_zero, one_mul] at h1 h2
    simp only [Φ]
    push_cast at h2
    rw [h1, h2, ibp hC (by linarith : (0:ℝ) < σ)]
    push_cast; ring
  have hfr : ∃ᶠ z in 𝓝[≠] (2:ℂ), LFunction χ z = Φ z := by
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
  have heq := hf.eqOn_of_preconnected_of_frequently_eq hΦ
    (convex_halfSpace_re_gt 0).isPreconnected h2U hfr
  have hxU : (x : ℂ) ∈ U := by simp [U, hx]
  rw [heq hxU]
  simp only [Φ]
  have hL := Lap_real (H χ) 0 (x + 1)
  simp only [pow_zero, one_mul] at hL
  push_cast at hL
  rw [hL]
  have hx1 : (x : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (ne_of_gt (show (0:ℝ) < x + 1 by linarith))
  refine mul_ne_zero (by exact_mod_cast hx.ne') (mul_ne_zero hx1 ?_)
  rw [Complex.ofReal_ne_zero]
  refine ne_of_gt ?_
  have hi := hint (x + 1) (by linarith)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun v => H χ v * Real.exp (-((x + 1) * v)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ =>
      (mul_nonneg (hHn v) (Real.exp_pos _).le : 0 ≤ H χ v * Real.exp (-((x + 1) * v))))) hi).2 ?_
  have hsub : Ioo 0 (Real.log 2) ⊆
      Function.support (fun v => H χ v * Real.exp (-((x + 1) * v))) ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, hv.1⟩
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1.le
    have h2 : Real.exp v < 2 := by
      have := Real.exp_lt_exp.2 hv.2; rwa [Real.exp_log two_pos] at this
    have hfl : ⌊Real.exp v⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
    have hpos : 0 < Real.exp v - 1 := by linarith [Real.add_one_lt_exp hv.1.ne', hv.1]
    simp only [Function.mem_support, H, hfl, Finset.Icc_self, Finset.sum_singleton, a,
      Nat.cast_one, map_one, one_re, one_mul]
    exact mul_ne_zero hpos.ne' (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)


/-! ### Instance: `χ₈`, hexagram mask 6 -/

/-- `χ₈` as a complex Dirichlet character mod 8. -/
abbrev chi8C : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)

/-- Partial sums of `χ₈` by residue mod 8. -/
def tbl (r : ℕ) : ℤ := if r = 1 ∨ r = 2 then 1 else if r = 5 ∨ r = 6 then -1 else 0

lemma chi8_re (k : ℕ) : a chi8C k = (ZMod.χ₈ (k : ZMod 8) : ℝ) := by
  simp [a, MulChar.ringHomComp_apply]

lemma tbl_step : ∀ r < 8, tbl r + (if (r + 1) % 2 = 0 then 0 else
    if (r + 1) % 8 = 1 ∨ (r + 1) % 8 = 7 then 1 else -1) = tbl ((r + 1) % 8) := by
  decide

lemma A_chi8 (n : ℕ) : A chi8C n = tbl (n % 8) := by
  induction n with
  | zero => simp [A, tbl]
  | succ n ih =>
    have hs : A chi8C (n + 1) = A chi8C n + a chi8C (n + 1) := by
      simp only [A]; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, ih, chi8_re, ZMod.χ₈_nat_eq_if_mod_eight]
    have h1 : (n + 1) % 2 = (n % 8 + 1) % 2 := by omega
    have h2 : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    rw [h1, h2]
    have := tbl_step (n % 8) (Nat.mod_lt _ (by norm_num))
    exact_mod_cast this

lemma cesaro_chi8 (n : ℕ) : 0 ≤ ∑ m ∈ Finset.range n, A chi8C m ∧
    ∑ m ∈ Finset.range n, A chi8C m ≤ 8 := by
  have hrw : ∑ m ∈ Finset.range n, A chi8C m =
      ((∑ m ∈ Finset.range n, tbl (m % 8) : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun m _ => A_chi8 m
  rw [hrw]
  rcases n with _ | m
  · simp
  · have := AegisOmega.LevelTwo.partial_bounds (f := fun m => tbl (m % 8)) (T := 8)
      (by norm_num) (fun k => by simp [Nat.add_mod_right]) (by decide)
      (fun k => by unfold tbl; split_ifs <;> norm_num)
      (by unfold AegisOmega.LevelTwo.S; decide) m
    unfold AegisOmega.LevelTwo.S at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

lemma chi8C_ne_one : chi8C ≠ 1 :=
  AegisOmega.Hexagram.ringHomComp_ne_one _ (ZMod.unitOfCoprime 3 (by norm_num)) (by decide)

/-- **ZL-18.** Mask 6 (`χ₈`, even): `L(x, χ₈) ≠ 0` for all real `x > 0`. -/
theorem L_chi8_ne_zero {x : ℝ} (hx : 0 < x) : LFunction chi8C x ≠ 0 :=
  LFunction_ofReal_ne_zero_riesz chi8C_ne_one
    (fun n => by simp [MulChar.ringHomComp_apply]) cesaro_chi8 hx

/-- All three nontrivial characters mod 8 (hexagram masks 2, 4, 6) are nonzero at `1/2`. -/
theorem lower_trigram_L_half_ne_zero :
    LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (1 / 2) ≠ 0 ∧
    LFunction (ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 8) (1 / 2) ≠ 0 ∧
    LFunction chi8C (1 / 2) ≠ 0 := by
  have h := L_chi8_ne_zero (x := 1 / 2) (by norm_num)
  push_cast at h
  exact ⟨AegisOmega.Hexagram.L_half_ne_zero.1, AegisOmega.Hexagram.L_half_ne_zero.2, h⟩

end

end AegisOmega.Riesz
