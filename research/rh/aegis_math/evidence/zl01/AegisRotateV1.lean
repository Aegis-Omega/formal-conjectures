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

import AegisRieszV1

/-!
# ZL-20: Riesz positivity for the real part of a complex character

Generic form of ZL-18 for a real sequence `f` with `|f| ≤ 1` and `f 1 > 0`: if its Cesàro sums
`∑_{m<n} ∑_{k≤m} f k` lie in `[0, B (n+1)]` (linear growth allowed), then any function analytic on
`Re s > 0` that equals the Dirichlet series of `f` for real `s > 1` is real and positive at every
real `x > 0` (`re_pos_of_riesz`). Applied to `R(s) = (L(s,χ) + conj L(conj s, χ)) / 2`, which at
real `x` is `Re L(x, χ)`, this gives `L(x, χ) ≠ 0` for every real `x > 0` and every complex
character whose real part passes the finite check (`LFunction_ne_zero_of_re_riesz`).

Instance (`Mod16.LFunction_mod16_ne_zero`): every Dirichlet character `χ ≠ 1` mod 16, real or
complex, has `L(x, χ) ≠ 0` for all real `x > 0`. The characters are classified by `χ(5) ∈ {±1, ±i}`
and `χ(15) = ±1`; for each case `Re χ` is an integer table and its Cesàro sums are
`TC(n mod 16) + c·⌊n/16⌋` with `TC ≥ 0`, `c ≥ 0`, checked by kernel `decide`.

Real points only; RH is not proved.
-/

namespace AegisOmega.Rotate
open Complex Set MeasureTheory Filter Topology DirichletCharacter
open AegisOmega.IntegralLandau
noncomputable section

variable (f : ℕ → ℝ)

/-- Partial sums. -/
def AF (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, f k

/-- Partial sums at `e^v`. -/
def gF (v : ℝ) : ℝ := AF f ⌊Real.exp v⌋₊

/-- Riesz mean of order one at `e^v`. -/
def HF (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, f k * (Real.exp v - k)

/-- Continuous form of `HF` while `⌊e^v⌋ ≤ M`. -/
def KF (M : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 M, f k * max (Real.exp v - k) 0

lemma measurable_gF : Measurable (gF f) :=
  (measurable_from_nat (f := AF f)).comp (Nat.measurable_floor.comp Real.measurable_exp)

lemma HF_eq_KF {M : ℕ} {w : ℝ} (hw : ⌊Real.exp w⌋₊ ≤ M) : HF f w = KF f M w := by
  unfold HF KF
  calc _ = ∑ k ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, f k * max (Real.exp w - k) 0 := by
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

lemma HF_continuous : Continuous (HF f) := continuous_iff_continuousAt.2 fun v =>
  (continuous_finsetSum _ fun k _ => continuous_const.mul
    ((Real.continuous_exp.sub continuous_const).max continuous_const) :
      Continuous (KF f ⌊Real.exp v⌋₊)).continuousAt.congr
    (Filter.eventually_of_mem (AegisOmega.Riesz.nhds_floor v) fun w hw =>
      (HF_eq_KF f (AegisOmega.Riesz.floor_le_of_mem hw)).symm)

lemma HF_hasDerivWithinAt (v : ℝ) :
    HasDerivWithinAt (HF f) (gF f v * Real.exp v) (Ici v) v := by
  set n := ⌊Real.exp v⌋₊ with hn
  have hL : HasDerivAt (fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k))
      (gF f v * Real.exp v) v := by
    have he : gF f v * Real.exp v = ∑ k ∈ Finset.Icc 1 n, f k * Real.exp v := by
      rw [gF, AF, Finset.sum_mul]
    rw [he]
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 n)
      (A := fun k w => f k * (Real.exp w - k)) (A' := fun k => f k * Real.exp v)
      (x := v) fun k _ => ((Real.hasDerivAt_exp v).sub_const _).const_mul _
  have hev : HF f =ᶠ[𝓝[≥] v] fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k) := by
    filter_upwards [nhdsWithin_le_nhds (AegisOmega.Riesz.nhds_floor v), self_mem_nhdsWithin]
      with w hw hwv
    have hfl : ⌊Real.exp w⌋₊ = n :=
      le_antisymm (AegisOmega.Riesz.floor_le_of_mem hw) (Nat.floor_le_floor (Real.exp_le_exp.2 hwv))
    simp only [HF, hfl]
  exact hL.hasDerivWithinAt.congr_of_eventuallyEq hev rfl

lemma sum_weight (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k * ((n : ℝ) - k) = ∑ m ∈ Finset.range n, AF f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ← ih, AF]
    push_cast
    rw [sub_self, mul_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

lemma HF_formula (v : ℝ) : HF f v = ∑ m ∈ Finset.range ⌊Real.exp v⌋₊, AF f m +
    (Real.exp v - ⌊Real.exp v⌋₊) * AF f ⌊Real.exp v⌋₊ := by
  unfold HF
  rw [← sum_weight, AF, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {f}

lemma HF_bounds {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF f m ∧
    ∑ m ∈ Finset.range n, AF f m ≤ B * (n + 1)) (v : ℝ) :
    0 ≤ HF f v ∧ HF f v ≤ 3 * B * Real.exp v := by
  set n := ⌊Real.exp v⌋₊
  set θ := Real.exp v - n with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le (Real.exp_pos v).le]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one (Real.exp v)]
  have h0 := hC n
  have h1 := hC (n + 1)
  rw [Finset.sum_range_succ] at h1
  have hB : 0 ≤ B := by have := hC 0; simp at this; linarith
  have hH : HF f v = (1 - θ) * ∑ m ∈ Finset.range n, AF f m +
      θ * (∑ m ∈ Finset.range n, AF f m + AF f n) := by rw [HF_formula]; ring
  rw [hH]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) h0.1) (mul_nonneg hθ0 h1.1)
  · rcases Nat.eq_zero_or_pos n with hn0 | hnp
    · have : ∑ m ∈ Finset.range n, AF f m + AF f n = 0 := by
        rw [hn0]; simp [AF]
      rw [this, hn0]; simp; positivity
    · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hnp
      have hnv : (n:ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
      push_cast at h1
      nlinarith [mul_le_mul_of_nonneg_left h0.2 (by linarith : (0:ℝ) ≤ 1 - θ),
        mul_le_mul_of_nonneg_left h1.2 hθ0, mul_le_mul_of_nonneg_left hnv hB]

lemma AF_abs_le (hf : ∀ k, |f k| ≤ 1) (n : ℕ) : |AF f n| ≤ n := by
  unfold AF
  calc _ ≤ ∑ k ∈ Finset.Icc 1 n, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := Finset.sum_le_sum fun k _ => hf k
    _ = n := by simp

lemma integrableOn_exp_bound {F : ℝ → ℝ} (hm : Measurable F) {K : ℝ}
    (hb : ∀ v, |F v| ≤ K * Real.exp v) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun v => F v * Real.exp (-(σ * v))) (Ioi 0) := by
  have hi := (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < σ - 1)).const_mul K
  refine hi.mono' (hm.mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |F v| * Real.exp (-(σ * v)) ≤ K * Real.exp v * Real.exp (-(σ * v)) :=
        mul_le_mul_of_nonneg_right (hb v) (Real.exp_pos _).le
    _ = K * Real.exp (-(σ - 1) * v) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma gF_abs_le (hf : ∀ k, |f k| ≤ 1) (v : ℝ) : |gF f v| ≤ 1 * Real.exp v := by
  rw [one_mul, gF]
  exact (AF_abs_le hf _).trans (Nat.floor_le (Real.exp_pos v).le)

lemma HF_abs_le {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF f m ∧
    ∑ m ∈ Finset.range n, AF f m ≤ B * (n + 1)) (v : ℝ) : |HF f v| ≤ 3 * B * Real.exp v := by
  have h := HF_bounds hC v
  rw [abs_of_nonneg h.1]; exact h.2

lemma HF_zero : HF f 0 = 0 := by simp [HF]

/-- Integration by parts on `(0, ∞)` for `σ > 1`. -/
lemma ibp (hf : ∀ k, |f k| ≤ 1) {B : ℝ} (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF f m ∧
    ∑ m ∈ Finset.range n, AF f m ≤ B * (n + 1)) {σ : ℝ} (hσ : 1 < σ) :
    ∫ v in Ioi (0:ℝ), gF f v * Real.exp (-(σ * v)) =
      (σ + 1) * ∫ v in Ioi (0:ℝ), HF f v * Real.exp (-((σ + 1) * v)) := by
  have hg := integrableOn_exp_bound (measurable_gF f) (gF_abs_le hf) hσ
  have hH := integrableOn_exp_bound (HF_continuous f).measurable (HF_abs_le hC)
    (by linarith : 1 < σ + 1)
  set F' : ℝ → ℝ := fun v => gF f v * Real.exp (-(σ * v)) -
    (σ + 1) * (HF f v * Real.exp (-((σ + 1) * v)))
  have hF' : IntegrableOn F' (Ioi 0) := hg.sub (hH.const_mul _)
  set u : ℝ → ℝ := fun v => HF f v * Real.exp (-((σ + 1) * v))
  have hderiv : ∀ v, HasDerivWithinAt u (F' v) (Ioi v) v := by
    intro v
    have h1 := (HF_hasDerivWithinAt f v).mono Ioi_subset_Ici_self
    have h2 : HasDerivAt (fun w => Real.exp (-((σ + 1) * w)))
        (Real.exp (-((σ + 1) * v)) * (-(σ + 1))) v := by
      have := ((hasDerivAt_id v).const_mul (σ + 1)).neg.exp
      simpa using this
    refine (h1.mul h2.hasDerivWithinAt).congr_deriv ?_
    have he : Real.exp v * Real.exp (-((σ + 1) * v)) = Real.exp (-(σ * v)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [F']
    linear_combination gF f v * he
  have hu : Tendsto u atTop (𝓝 0) := by
    have hB0 : Tendsto (fun T : ℝ => 3 * B * Real.exp (-(σ * T))) atTop (𝓝 0) := by
      have : Tendsto (fun T : ℝ => -(σ * T)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by linarith))
      simpa using (Real.tendsto_exp_atBot.comp this).const_mul (3 * B)
    refine squeeze_zero_norm (fun T => ?_) hB0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |HF f T| * Real.exp (-((σ + 1) * T)) ≤ 3 * B * Real.exp T * Real.exp (-((σ + 1) * T)) :=
          mul_le_mul_of_nonneg_right (HF_abs_le hC T) (Real.exp_pos _).le
      _ = 3 * B * Real.exp (-(σ * T)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hF' tendsto_id
  have hlim' : Tendsto (fun T => ∫ v in (0:ℝ)..T, F' v) atTop (𝓝 0) := by
    refine hu.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (HF_continuous f |>.mul (by fun_prop)).continuousOn (fun v _ => hderiv v)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 (hF'.mono_set Ioc_subset_Ioi_self))]
    simp [u, HF_zero]
  have h0 : ∫ v in Ioi (0:ℝ), F' v = 0 := tendsto_nhds_unique hlim hlim'
  rw [integral_sub hg (hH.const_mul _), integral_const_mul] at h0
  linarith

/-- Abel summation for a bounded real sequence. -/
lemma LSeries_eq_Lap (hf : ∀ k, |f k| ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (f n : ℂ)) s = s * Lap (gF f) 0 s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖((f k : ℝ) : ℂ)‖) =O[atTop]
      fun n => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := Finset.sum_le_sum fun k _ => by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hf k
      _ = n := by simp
  rw [LSeries_eq_mul_integral' (fun n => (f n : ℂ)) zero_le_one hs hO]
  congr 1
  have hcv := integral_comp_exp_Ioi
    (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((f k : ℝ) : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hcv
  rw [← hcv, Lap]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [Complex.real_smul, AegisOmega.GqAnalytic.cpow_exp, gF, AF, pow_zero, one_mul]
  push_cast
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

/-- **ZL-20 (generic).** A function analytic on `Re s > 0` that agrees with the Dirichlet series of
`f` at real `s > 1` takes a positive real value at every real `x > 0`. -/
theorem re_pos_of_riesz (hf : ∀ k, |f k| ≤ 1) (hf1 : 0 < f 1) {B : ℝ}
    (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF f m ∧ ∑ m ∈ Finset.range n, AF f m ≤ B * (n + 1))
    {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re})
    (hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (f n : ℂ)) σ) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ R x = r := by
  have hHn : ∀ v, 0 ≤ HF f v := fun v => (HF_bounds hC v).1
  have hint : ∀ σ : ℝ, 1 < σ → IntegrableOn (fun v => HF f v * Real.exp (-(σ * v))) (Ioi 0) :=
    fun σ hσ => integrableOn_exp_bound (HF_continuous f).measurable (HF_abs_le hC) hσ
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
  have hLap : AnalyticOnNhd ℂ (Lap (HF f) 0) {z : ℂ | 1 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_Lap hHn (HF_continuous f).measurable
      hint 0 hz).differentiableAt.differentiableWithinAt) hopen
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  set Φ : ℂ → ℂ := fun s => s * ((s + 1) * Lap (HF f) 0 (s + 1))
  have hΦ : AnalyticOnNhd ℂ Φ U := fun z hz => by
    have hz1 : 1 < (z + 1).re := by
      simp only [add_re, one_re]; have : 0 < z.re := hz; linarith
    have hc : AnalyticAt ℂ (fun s : ℂ => Lap (HF f) 0 (s + 1)) z :=
      (hLap (z + 1) hz1).comp (f := fun s : ℂ => s + 1) (analyticAt_id.add analyticAt_const)
    exact analyticAt_id.mul ((analyticAt_id.add analyticAt_const).mul hc)
  have hreal : ∀ σ : ℝ, 1 < σ → R σ = Φ σ := by
    intro σ hσ
    rw [hRσ σ hσ, LSeries_eq_Lap hf (by simpa using hσ)]
    have h1 := Lap_real (gF f) 0 σ
    have h2 := Lap_real (HF f) 0 (σ + 1)
    simp only [pow_zero, one_mul] at h1 h2
    simp only [Φ]
    push_cast at h2
    rw [h1, h2, ibp hf hC hσ]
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
  have hL := Lap_real (HF f) 0 (x + 1)
  simp only [pow_zero, one_mul] at hL
  push_cast at hL
  rw [hL]
  set I := ∫ v in Ioi (0:ℝ), HF f v * Real.exp (-((x + 1) * v))
  refine ⟨x * ((x + 1) * I), ?_, by push_cast; ring⟩
  refine mul_pos hx (mul_pos (by linarith) ?_)
  have hi := hint (x + 1) (by linarith)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun v => HF f v * Real.exp (-((x + 1) * v)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ =>
      (mul_nonneg (hHn v) (Real.exp_pos _).le : 0 ≤ HF f v * Real.exp (-((x + 1) * v))))) hi).2 ?_
  have hsub : Ioo 0 (Real.log 2) ⊆
      Function.support (fun v => HF f v * Real.exp (-((x + 1) * v))) ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, hv.1⟩
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1.le
    have h2 : Real.exp v < 2 := by
      have := Real.exp_lt_exp.2 hv.2; rwa [Real.exp_log two_pos] at this
    have hfl : ⌊Real.exp v⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
    have hpos : 0 < Real.exp v - 1 := by linarith [Real.add_one_lt_exp hv.1.ne', hv.1]
    simp only [Function.mem_support, HF, hfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    exact mul_ne_zero (mul_ne_zero hf1.ne' hpos.ne') (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)

/-- Real part of the Dirichlet series of a character at real `σ > 1`. -/
lemma LSeries_re_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) :
    LSeries (fun n => ((χ n).re : ℂ)) σ =
      (LSeries (fun n => χ n) σ + (starRingEnd ℂ) (LSeries (fun n => χ n) σ)) / 2 := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  unfold LSeries
  rw [conj_tsum, ← hsum.tsum_add (Complex.summable_conj.2 hsum), ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg _), map_div₀, Complex.conj_ofReal,
    Complex.re_eq_add_conj]
  ring

/-- **ZL-20.** A complex character whose real part passes the order-one Riesz check has no real
zero `x > 0`. -/
theorem LFunction_ne_zero_of_re_riesz {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {B : ℝ}
    (hC : ∀ n, 0 ≤ ∑ m ∈ Finset.range n, AF (fun k => (χ k).re) m ∧
      ∑ m ∈ Finset.range n, AF (fun k => (χ k).re) m ≤ B * (n + 1))
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  set R : ℂ → ℂ := fun s => (LFunction χ s + (starRingEnd ℂ) (LFunction χ ((starRingEnd ℂ) s))) / 2
  have hd : Differentiable ℂ R := by
    intro z
    have h1 := differentiable_LFunction hχ z
    have h2 : DifferentiableAt ℂ (starRingEnd ℂ ∘ LFunction χ ∘ starRingEnd ℂ) z :=
      differentiableAt_conj_conj_iff.mpr (differentiable_LFunction hχ _)
    exact (h1.add h2).div_const 2
  have hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re} :=
    hd.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re)
  have hf : ∀ k : ℕ, |(χ k).re| ≤ 1 := fun k =>
    (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
  have hf1 : 0 < (fun k : ℕ => (χ k).re) 1 := by simp
  have hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (((χ n).re : ℝ) : ℂ)) σ := by
    intro σ hσ
    rw [LSeries_re_eq χ hσ, ← LFunction_eq_LSeries χ (by simpa using hσ)]
    simp only [R, Complex.conj_ofReal]
  obtain ⟨r, hr, hRx⟩ := re_pos_of_riesz hf hf1 hC hR hRσ hx
  intro h0
  have : R x = 0 := by simp only [R, Complex.conj_ofReal, h0, map_zero, add_zero, zero_div]
  rw [this] at hRx
  exact hr.ne' (by exact_mod_cast hRx.symm)


/-! ### All characters mod 16 -/

namespace Mod16

/-- Value of a character mod 16 at the residue `r`, from `e = χ 15` and `u = χ 5`. -/
def V (e u : ℂ) (r : ℕ) : ℂ :=
  if r = 1 then 1 else if r = 3 then e * (u * (u * u)) else if r = 5 then u else
  if r = 7 then e * (u * u) else if r = 9 then u * u else if r = 11 then e * u else
  if r = 13 then u * (u * u) else if r = 15 then e else 0

lemma nonunit_of_mul {a b : ZMod 16} (h : a * b = 0) (hb : b ≠ 0) : ¬ IsUnit a :=
  fun hu => hb (hu.mul_right_eq_zero.1 h)

lemma hval (χ : DirichletCharacter ℂ 16) (k : ℕ) : χ k = V (χ 15) (χ 5) (k % 16) := by
  have hk : ((k : ℕ) : ZMod 16) = ((k % 16 : ℕ) : ZMod 16) := (ZMod.natCast_mod k 16).symm
  rw [hk]
  have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
  generalize k % 16 = r at hr ⊢
  interval_cases r
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 1) (by decide) (by decide))
  · simp only [V]; norm_num
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
    rw [show (3 : ZMod 16) = 15 * (5 * (5 * 5)) by decide]
    simp only [map_mul]
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
    rw [show (7 : ZMod 16) = 15 * (5 * 5) by decide]
    simp only [map_mul]
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
    rw [show (9 : ZMod 16) = 5 * 5 by decide]
    simp only [map_mul]
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
    rw [show (11 : ZMod 16) = 15 * 5 by decide]
    simp only [map_mul]
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num
    rw [show (13 : ZMod 16) = 5 * (5 * 5) by decide]
    simp only [map_mul]
  · simp only [V]; norm_num
    exact χ.map_nonunit (nonunit_of_mul (b := 8) (by decide) (by decide))
  · simp only [V]; norm_num

lemma u_cases (χ : DirichletCharacter ℂ 16) :
    χ 5 = 1 ∨ χ 5 = -1 ∨ χ 5 = Complex.I ∨ χ 5 = -Complex.I := by
  have hu4 : χ 5 ^ 4 = 1 := by
    rw [← map_pow, show (5 : ZMod 16) ^ 4 = 1 by decide, map_one]
  have h : (χ 5 - 1) * (χ 5 + 1) * ((χ 5 - Complex.I) * (χ 5 + Complex.I)) = 0 := by
    linear_combination hu4 - (χ 5 ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · left; exact sub_eq_zero.1 h
    · right; left; exact eq_neg_of_add_eq_zero_left h
  · rcases mul_eq_zero.1 h with h | h
    · right; right; left; exact sub_eq_zero.1 h
    · right; right; right; exact eq_neg_of_add_eq_zero_left h

lemma e_cases (χ : DirichletCharacter ℂ 16) : χ 15 = 1 ∨ χ 15 = -1 := by
  have he2 : χ 15 ^ 2 = 1 := by
    rw [← map_pow, show (15 : ZMod 16) ^ 2 = 1 by decide, map_one]
  have h : (χ 15 - 1) * (χ 15 + 1) = 0 := by linear_combination he2
  rcases mul_eq_zero.1 h with h | h
  · left; exact sub_eq_zero.1 h
  · right; exact eq_neg_of_add_eq_zero_left h

lemma AF_of_table {f : ℕ → ℝ} (Tf TA : ℕ → ℤ) (hf : ∀ k, f k = Tf (k % 16)) (hA0 : TA 0 = 0)
    (hstep : ∀ r < 16, TA ((r + 1) % 16) = TA r + Tf ((r + 1) % 16)) (k : ℕ) :
    AF f k = TA (k % 16) := by
  induction k with
  | zero => simp [AF, hA0]
  | succ k ih =>
    have hs : AF f (k + 1) = AF f k + f (k + 1) := by
      simp only [AF]; rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hs, ih, hf, show (k + 1) % 16 = (k % 16 + 1) % 16 by omega]
    exact_mod_cast (hstep (k % 16) (Nat.mod_lt _ (by norm_num))).symm

lemma cesaro_of_table {f : ℕ → ℝ} (TA TC : ℕ → ℤ) (c M : ℤ)
    (hA : ∀ k, AF f k = TA (k % 16)) (hC0 : TC 0 = 0)
    (hstep : ∀ r < 16, TC ((r + 1) % 16) + c * (if r = 15 then 1 else 0) = TC r + TA r)
    (hTC : ∀ r < 16, 0 ≤ TC r ∧ TC r ≤ M) (hc : 0 ≤ c) (n : ℕ) :
    0 ≤ ∑ m ∈ Finset.range n, AF f m ∧
      ∑ m ∈ Finset.range n, AF f m ≤ ((M + c : ℤ) : ℝ) * (n + 1) := by
  have hint : ∀ n : ℕ, ∑ m ∈ Finset.range n, TA (m % 16) = TC (n % 16) + c * (n / 16 : ℕ) := by
    intro n
    induction n with
    | zero => simp [hC0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h := hstep (n % 16) (Nat.mod_lt _ (by norm_num))
      rw [show (n + 1) % 16 = (n % 16 + 1) % 16 by omega]
      by_cases h15 : n % 16 = 15
      · rw [if_pos h15] at h
        rw [show (n + 1) / 16 = n / 16 + 1 by omega]; push_cast; linarith
      · rw [if_neg h15] at h
        rw [show (n + 1) / 16 = n / 16 by omega]; linarith
  have hre : ∑ m ∈ Finset.range n, AF f m = ((TC (n % 16) + c * (n / 16 : ℕ) : ℤ) : ℝ) := by
    rw [← hint]; push_cast; exact Finset.sum_congr rfl fun m _ => hA m
  rw [hre]
  have hT := hTC (n % 16) (Nat.mod_lt _ (by norm_num))
  have hM : 0 ≤ M := (hTC 0 (by norm_num)).1.trans (hTC 0 (by norm_num)).2
  have hd : ((n / 16 : ℕ) : ℤ) ≤ n := by exact_mod_cast Nat.div_le_self n 16
  constructor
  · exact_mod_cast add_nonneg hT.1 (mul_nonneg hc (Nat.cast_nonneg _))
  · have : TC (n % 16) + c * (n / 16 : ℕ) ≤ (M + c) * ((n : ℤ) + 1) := by
      nlinarith [mul_le_mul_of_nonneg_left hd hc]
    exact_mod_cast this

lemma close {χ : DirichletCharacter ℂ 16} (hχ : χ ≠ 1) (Tf TA TC : ℕ → ℤ) (c M : ℤ)
    (hf : ∀ k : ℕ, (χ k).re = Tf (k % 16)) (hA0 : TA 0 = 0)
    (hAs : ∀ r < 16, TA ((r + 1) % 16) = TA r + Tf ((r + 1) % 16)) (hC0 : TC 0 = 0)
    (hCs : ∀ r < 16, TC ((r + 1) % 16) + c * (if r = 15 then 1 else 0) = TC r + TA r)
    (hTC : ∀ r < 16, 0 ≤ TC r ∧ TC r ≤ M) (hc : 0 ≤ c) {x : ℝ} (hx : 0 < x) :
    LFunction χ x ≠ 0 :=
  LFunction_ne_zero_of_re_riesz χ hχ
    (cesaro_of_table TA TC c M (AF_of_table Tf TA hf hA0 hAs) hC0 hCs hTC hc) hx

/-- Table `f` for case A. -/
def tfA (r : ℕ) : ℤ := [0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1, 0, 1].getD r 0

/-- Table `a` for case A. -/
def taA (r : ℕ) : ℤ := [0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, -1, -1, 0].getD r 0

/-- Table `c` for case A. -/
def tcA (r : ℕ) : ℤ := [0, 0, 1, 2, 2, 2, 1, 0, 0, 0, 1, 2, 2, 2, 1, 0].getD r 0

/-- Table `f` for case B. -/
def tfB (r : ℕ) : ℤ := [0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1].getD r 0

/-- Table `a` for case B. -/
def taB (r : ℕ) : ℤ := [0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0].getD r 0

/-- Table `c` for case B. -/
def tcB (r : ℕ) : ℤ := [0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6, 6, 7, 8].getD r 0

/-- Table `f` for case C. -/
def tfC (r : ℕ) : ℤ := [0, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, -1].getD r 0

/-- Table `a` for case C. -/
def taC (r : ℕ) : ℤ := [0, 1, 1, 2, 2, 1, 1, 0, 0, 1, 1, 2, 2, 1, 1, 0].getD r 0

/-- Table `c` for case C. -/
def tcC (r : ℕ) : ℤ := [0, 0, 1, 2, 4, 6, 7, 8, 8, 8, 9, 10, 12, 14, 15, 16].getD r 0

/-- Table `f` for case D. -/
def tfD (r : ℕ) : ℤ := [0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1].getD r 0

/-- Table `a` for case D. -/
def taD (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 0, 0, -1, -1, -1, -1, -1, -1, 0].getD r 0

/-- Table `c` for case D. -/
def tcD (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 6, 6, 5, 4, 3, 2, 1, 0].getD r 0

/-- Table `f` for case E. -/
def tfE (r : ℕ) : ℤ := [0, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1].getD r 0

/-- Table `a` for case E. -/
def taE (r : ℕ) : ℤ := [0, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 0].getD r 0

/-- Table `c` for case E. -/
def tcE (r : ℕ) : ℤ := [0, 0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16].getD r 0

lemma one_of (χ : DirichletCharacter ℂ 16) (he : χ 15 = 1) (hu : χ 5 = 1) : χ = 1 := by
  refine MulChar.ext fun a => ?_
  rw [MulChar.one_apply_coe]
  have hv : ((a : ZMod 16).val : ZMod 16) = (a : ZMod 16) := ZMod.natCast_zmod_val _
  have hcop : Nat.Coprime (a : ZMod 16).val 16 := by
    rw [← ZMod.isUnit_iff_coprime, hv]; exact a.isUnit
  rw [← hv, hval, he, hu]
  rw [Nat.mod_eq_of_lt (ZMod.val_lt (a : ZMod 16))]
  have hlt : (a : ZMod 16).val < 16 := ZMod.val_lt _
  generalize (a : ZMod 16).val = r at hlt hcop
  interval_cases r <;> simp_all [V] <;> norm_num at hcop

/-- **ZL-20.** Every nontrivial Dirichlet character mod 16 has no real zero `x > 0`. -/
theorem LFunction_mod16_ne_zero (χ : DirichletCharacter ℂ 16) (hχ : χ ≠ 1) {x : ℝ}
    (hx : 0 < x) : LFunction χ x ≠ 0 := by
  have hf : ∀ k : ℕ, (χ k).re = (V (χ 15) (χ 5) (k % 16)).re := fun k => by rw [hval]
  rcases e_cases χ with he | he <;> rcases u_cases χ with hu | hu | hu | hu <;>
    rw [he, hu] at hf
  · exact absurd (one_of χ he hu) hχ
  · refine close hχ tfA taA tcA 0 2 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfA]
  · refine close hχ tfD taD tcD 0 6 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfD]
  · refine close hχ tfD taD tcD 0 6 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfD]
  · refine close hχ tfB taB tcB 8 8 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfB]
  · refine close hχ tfC taC tcC 16 16 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfC]
  · refine close hχ tfE taE tcE 16 16 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfE]
  · refine close hχ tfE taE tcE 16 16 (fun k => ?_) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by norm_num) hx
    rw [hf k]
    have hr : k % 16 < 16 := Nat.mod_lt _ (by norm_num)
    generalize k % 16 = r at hr ⊢
    interval_cases r <;> simp [V, tfE]

end Mod16

end

end AegisOmega.Rotate
