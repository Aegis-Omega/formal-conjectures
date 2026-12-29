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

import AegisCertV1

/-!
# ZL-25: order-three Riesz means and certificates

Generic part: for a real sequence `f` with `|f| ≤ 1`, `f 1 > 0`, the order-three Riesz mean
`H₃(v) = ∑_{k ≤ e^v} f k (e^v - k)³` gives, after three integrations by parts,
`L(σ) = σ(σ+1)(σ+2)(σ+3)/6 · ∫ H₃ e^{-(σ+3)v}` for `σ > 1`. If `0 ≤ H₃ ≤ B e^{3v}`, the right side
is analytic and positive on `σ > 0` (`re_pos_of_riesz3`), which gives `L(x, χ) ≠ 0` through the
rotated real part (`LFunction_ne_zero_of_rot_riesz3`).

Finite check: `H₃(n+θ) = S₃ + 3θS₂ + 3θ²S₁ + θ³S₀` has Bernstein coefficients `S₃(n)`,
`S₃(n)+S₂(n)`, `S₃(n)+2S₂(n)+S₁(n)`, `S₃(n+1)`. For period `P`, `S₃(Pq+r)` is a cubic in `q` with
integer vector coefficients, computed in Lean (`TF`, `E1`, `E2`, `G3`). Since `q` is an integer,
a cubic `p` is checked through `p(0)` and the coefficients of `p(q'+1)` (`Pos3`), all by kernel
`decide` with the ZL-24 interval bounds.

Real points only; RH is not proved.
-/

namespace AegisOmega.ThreeR
open Complex Set MeasureTheory Filter Topology DirichletCharacter Real
open AegisOmega.IntegralLandau AegisOmega.Rotate AegisOmega.SqrtTwo AegisOmega.Zeta16
open AegisOmega.OrderTwo
open AegisOmega.Cert (V vadd vsmul evA evA_vadd evA_vsmul posA nrmA posA_le evA_le_nrm β β_abs
  ζ ζ_norm ζ_pow_re_pos e_cases u_cases one_of Tv hf Zr dif eq_of_Zr zero_of_Zr accum TA TC c1 TD
  GG E Rel rel_real step_mod AF_eq S1_eq S2_eq ev_nonneg LbF UbF BndOK bnd_sound)
noncomputable section

variable (f : ℕ → ℝ)

/-- Order-three Riesz mean at `e^v`. -/
def H3 (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, f k * (Real.exp v - k) ^ 3

/-- Continuous form of `H3` while `⌊e^v⌋ ≤ M`. -/
def K3 (M : ℕ) (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 M, f k * (max (Real.exp v - k) 0) ^ 3

lemma H3_eq_K3 {M : ℕ} {w : ℝ} (hw : ⌊Real.exp w⌋₊ ≤ M) : H3 f w = K3 f M w := by
  unfold H3 K3
  calc _ = ∑ k ∈ Finset.Icc 1 ⌊Real.exp w⌋₊, f k * (max (Real.exp w - k) 0) ^ 3 := by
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

lemma H3_continuous : Continuous (H3 f) := continuous_iff_continuousAt.2 fun v =>
  (continuous_finsetSum _ fun k _ => continuous_const.mul
    (((Real.continuous_exp.sub continuous_const).max continuous_const).pow 3) :
      Continuous (K3 f ⌊Real.exp v⌋₊)).continuousAt.congr
    (Filter.eventually_of_mem (AegisOmega.Riesz.nhds_floor v) fun w hw =>
      (H3_eq_K3 f (AegisOmega.Riesz.floor_le_of_mem hw)).symm)

lemma H3_hasDerivWithinAt (v : ℝ) :
    HasDerivWithinAt (H3 f) (3 * H2 f v * Real.exp v) (Ici v) v := by
  set n := ⌊Real.exp v⌋₊ with hn
  have hL : HasDerivAt (fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k) ^ 3)
      (3 * H2 f v * Real.exp v) v := by
    have he : 3 * H2 f v * Real.exp v = ∑ k ∈ Finset.Icc 1 n,
        f k * (((3 : ℕ) : ℝ) * (Real.exp v - k) ^ (3 - 1) * Real.exp v) := by
      rw [show H2 f v = ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp v - k) ^ 2 from rfl, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [he]
    exact HasDerivAt.fun_sum (u := Finset.Icc 1 n)
      (A := fun k w => f k * (Real.exp w - k) ^ 3)
      (A' := fun k => f k * (((3 : ℕ) : ℝ) * (Real.exp v - k) ^ (3 - 1) * Real.exp v)) (x := v)
      fun k _ => (((Real.hasDerivAt_exp v).sub_const (k : ℝ)).pow 3).const_mul (f k)
  have hev : H3 f =ᶠ[𝓝[≥] v] fun w => ∑ k ∈ Finset.Icc 1 n, f k * (Real.exp w - k) ^ 3 := by
    filter_upwards [nhdsWithin_le_nhds (AegisOmega.Riesz.nhds_floor v), self_mem_nhdsWithin]
      with w hw hwv
    have hfl : ⌊Real.exp w⌋₊ = n :=
      le_antisymm (AegisOmega.Riesz.floor_le_of_mem hw) (Nat.floor_le_floor (Real.exp_le_exp.2 hwv))
    simp only [H3, hfl]
  exact hL.hasDerivWithinAt.congr_of_eventuallyEq hev rfl

variable {f}

lemma H3_zero : H3 f 0 = 0 := by simp [H3]

lemma exp_four_mul (v : ℝ) :
    Real.exp (4 * v) = Real.exp v * Real.exp v * Real.exp v * Real.exp v := by
  rw [show 4 * v = v + v + v + v by ring, Real.exp_add, Real.exp_add, Real.exp_add]

lemma H3_abs_le4 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) : |H3 f v| ≤ 6 * Real.exp (4 * v) := by
  rw [exp_four_mul, H3]
  have hev := (Real.exp_pos v).le
  calc _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, |f k * (Real.exp v - k) ^ 3| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, Real.exp v * Real.exp v * Real.exp v :=
        Finset.sum_le_sum fun k hk => by
        obtain ⟨h0, h1⟩ := term_abs_le hk
        rw [abs_mul, abs_of_nonneg (pow_nonneg h0 3)]
        have h2 : (Real.exp v - k) ^ 3 ≤ Real.exp v * Real.exp v * Real.exp v := by
          calc (Real.exp v - k) ^ 3 ≤ Real.exp v ^ 3 := pow_le_pow_left₀ h0 h1 3
            _ = _ := by ring
        nlinarith [hf k, abs_nonneg (f k), pow_nonneg h0 3]
    _ = ⌊Real.exp v⌋₊ * (Real.exp v * Real.exp v * Real.exp v) := by simp
    _ ≤ Real.exp v * (Real.exp v * Real.exp v * Real.exp v) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le hev) (by positivity)
    _ ≤ 6 * (Real.exp v * Real.exp v * Real.exp v * Real.exp v) := by
        nlinarith [Real.exp_pos v, pow_pos (Real.exp_pos v) 4]

lemma g3_abs_le4 (hf : ∀ k, |f k| ≤ 1) (v : ℝ) :
    |3 * H2 f v * Real.exp v| ≤ 6 * Real.exp (4 * v) := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos v), abs_of_pos (by norm_num : (0:ℝ) < 3),
    exp_four_mul]
  have := H2_abs_le3 hf v
  rw [exp_three_mul] at this
  nlinarith [Real.exp_pos v]

lemma ibp3 (hf : ∀ k, |f k| ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    ∫ v in Ioi (0:ℝ), H2 f v * Real.exp (-((σ + 2) * v)) =
      (σ + 3) / 3 * ∫ v in Ioi (0:ℝ), H3 f v * Real.exp (-((σ + 3) * v)) := by
  have h := ibp_gen (u := H3 f) (g := fun v => 3 * H2 f v * Real.exp v) (K := 6) (a := 4)
    (σ := σ + 3) (by linarith) H3_zero (H3_continuous f)
    ((measurable_const.mul (H2_continuous f).measurable).mul Real.measurable_exp)
    (H3_hasDerivWithinAt f) (H3_abs_le4 hf) (g3_abs_le4 hf)
  have h2 : ∫ v in Ioi (0:ℝ), 3 * H2 f v * Real.exp v * Real.exp (-((σ + 3) * v)) =
      3 * ∫ v in Ioi (0:ℝ), H2 f v * Real.exp (-((σ + 2) * v)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
  rw [h2] at h
  linarith

/-- **Order-three Riesz positivity.** -/
theorem re_pos_of_riesz3 (hf : ∀ k, |f k| ≤ 1) (hf1 : 0 < f 1) {B : ℝ}
    (hH : ∀ v, 0 ≤ H3 f v ∧ H3 f v ≤ B * Real.exp (3 * v))
    {R : ℂ → ℂ} (hR : AnalyticOnNhd ℂ R {s : ℂ | 0 < s.re})
    (hRσ : ∀ σ : ℝ, 1 < σ → R σ = LSeries (fun n => (f n : ℂ)) σ) {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 < r ∧ R x = r := by
  have hHn : ∀ v, 0 ≤ H3 f v := fun v => (hH v).1
  have hHb : ∀ v, |H3 f v| ≤ B * Real.exp (3 * v) := fun v => by
    rw [abs_of_nonneg (hH v).1]; exact (hH v).2
  have hint : ∀ σ : ℝ, 3 < σ → IntegrableOn (fun v => H3 f v * Real.exp (-(σ * v))) (Ioi 0) :=
    fun σ hσ => integrableOn_exp_bound2 (H3_continuous f).measurable hHb hσ
  have hopen : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const continuous_re
  have hLap : AnalyticOnNhd ℂ (Lap (H3 f) 0) {z : ℂ | 3 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hasDerivAt_Lap hHn (H3_continuous f).measurable
      hint 0 hz).differentiableAt.differentiableWithinAt) hopen
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  set Φ : ℂ → ℂ := fun s =>
    s * ((s + 1) * ((s + 2) / 2 * ((s + 3) / 3 * Lap (H3 f) 0 (s + 3))))
  have hΦ : AnalyticOnNhd ℂ Φ U := fun z hz => by
    have hz3 : 3 < (z + 3).re := by
      simp only [add_re]; have : 0 < z.re := hz; norm_num; linarith
    have hc : AnalyticAt ℂ (fun s : ℂ => Lap (H3 f) 0 (s + 3)) z :=
      (hLap (z + 3) hz3).comp (f := fun s : ℂ => s + 3) (analyticAt_id.add analyticAt_const)
    exact analyticAt_id.mul ((analyticAt_id.add analyticAt_const).mul
      (((analyticAt_id.add analyticAt_const).div_const).mul
        (((analyticAt_id.add analyticAt_const).div_const).mul hc)))
  have hreal : ∀ σ : ℝ, 1 < σ → R σ = Φ σ := by
    intro σ hσ
    rw [hRσ σ hσ, LSeries_eq_Lap hf (by simpa using hσ)]
    have h1 := Lap_real (gF f) 0 σ
    have h3 := Lap_real (H3 f) 0 (σ + 3)
    simp only [pow_zero, one_mul] at h1 h3
    simp only [Φ]
    push_cast at h3
    rw [h1, h3, ibp1 hf hσ, ibp2 hf hσ, ibp3 hf hσ]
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
  have hL := Lap_real (H3 f) 0 (x + 3)
  simp only [pow_zero, one_mul] at hL
  push_cast at hL
  rw [hL]
  set I := ∫ v in Ioi (0:ℝ), H3 f v * Real.exp (-((x + 3) * v))
  refine ⟨x * ((x + 1) * ((x + 2) / 2 * ((x + 3) / 3 * I))), ?_, by push_cast; ring⟩
  refine mul_pos hx (mul_pos (by linarith) (mul_pos (by linarith) (mul_pos (by linarith) ?_)))
  have hi := hint (x + 3) (by linarith)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun v => H3 f v * Real.exp (-((x + 3) * v)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ =>
      (mul_nonneg (hHn v) (Real.exp_pos _).le : 0 ≤ H3 f v * Real.exp (-((x + 3) * v))))) hi).2 ?_
  have hsub : Ioo 0 (Real.log 2) ⊆
      Function.support (fun v => H3 f v * Real.exp (-((x + 3) * v))) ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, hv.1⟩
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1.le
    have h2 : Real.exp v < 2 := by
      have := Real.exp_lt_exp.2 hv.2; rwa [Real.exp_log two_pos] at this
    have hfl : ⌊Real.exp v⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
    have hpos : 0 < Real.exp v - 1 := by linarith [Real.add_one_lt_exp hv.1.ne', hv.1]
    simp only [Function.mem_support, H3, hfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    exact mul_ne_zero (mul_ne_zero hf1.ne' (pow_ne_zero 3 hpos.ne')) (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)

/-- **Rotated order-three criterion.** -/
theorem LFunction_ne_zero_of_rot_riesz3 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (w : ℂ) (hw : ‖w‖ ≤ 1) (hw1 : 0 < w.re) {B : ℝ}
    (hH : ∀ v, 0 ≤ H3 (fun k => (w * χ k).re) v ∧
      H3 (fun k => (w * χ k).re) v ≤ B * Real.exp (3 * v))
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
  obtain ⟨r, hr, hRx⟩ := re_pos_of_riesz3 hf hf1 hH hR hRσ hx
  intro h0
  have : R x = 0 := by
    simp only [R, Complex.conj_ofReal, h0, mul_zero, map_zero, add_zero, zero_div]
  rw [this] at hRx
  exact hr.ne' (by exact_mod_cast hRx.symm)


/-! ### Third moments and tables -/

variable (f) in
/-- Third moment. -/
def S3 (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, f k * ((n : ℝ) - k) ^ 3

lemma S3_succ (n : ℕ) : S3 f (n + 1) = S3 f n + 3 * S2 f n + 3 * S1 f n + AF f n := by
  unfold S3 S2 S1 AF
  rw [Finset.sum_Icc_succ_top (by omega),
    show ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 0 from sub_self _, zero_pow three_ne_zero,
    mul_zero, add_zero, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

lemma H3_formula (v : ℝ) : H3 f v = S3 f ⌊Real.exp v⌋₊ +
    3 * (Real.exp v - ⌊Real.exp v⌋₊) * S2 f ⌊Real.exp v⌋₊ +
    3 * (Real.exp v - ⌊Real.exp v⌋₊) ^ 2 * S1 f ⌊Real.exp v⌋₊ +
    (Real.exp v - ⌊Real.exp v⌋₊) ^ 3 * AF f ⌊Real.exp v⌋₊ := by
  unfold H3 S3 S2 S1 AF
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

section Tables3
variable (T : ℕ → V) (P : ℕ)

/-- Increment of the third moment. -/
def X3 (r : ℕ) : V := vadd (vadd (vsmul 3 (TD T P r)) (vsmul 3 (TC T P r))) (TA T P r)

/-- Third moments over one period. -/
def TF (r : ℕ) : V := (accum (X3 T P) [] 0 P).getD r []

/-- Cubic coefficient. -/
def G3 : V := vsmul P (GG T P)

/-- Quadratic coefficient. -/
def E2 (r : ℕ) : V := vadd (vsmul ((3 * P / 2 : ℕ) : ℤ) (E T P 0)) (vsmul ((3 * r : ℕ) : ℤ) (GG T P))

/-- Linear coefficient at `r = 0`. -/
def E10 : V := dif (vadd (TF T P (P - 1)) (X3 T P (P - 1))) (vadd (E2 T P 0) (G3 T P))

/-- Linear coefficient. -/
def E1 (r : ℕ) : V :=
  (accum (fun r => vadd (vsmul 3 (E T P r)) (vsmul 3 (c1 T P))) (E10 T P) 0 P).getD r []

/-- The recurrences of the third moment, as vector identities. -/
def Rel3 : Prop :=
  Zr (TF T P 0) = true ∧
  ∀ r < P,
    Zr (dif (vadd (TF T P ((r + 1) % P)) (if r + 1 = P then
        vadd (vadd (E1 T P ((r + 1) % P)) (E2 T P ((r + 1) % P))) (G3 T P) else []))
      (vadd (TF T P r) (X3 T P r))) = true ∧
    Zr (dif (vadd (E1 T P ((r + 1) % P)) (if r + 1 = P then
        vadd (vsmul 2 (E2 T P ((r + 1) % P))) (vsmul 3 (G3 T P)) else []))
      (vadd (E1 T P r) (vadd (vsmul 3 (E T P r)) (vsmul 3 (c1 T P))))) = true ∧
    Zr (dif (vadd (E2 T P ((r + 1) % P)) (if r + 1 = P then vsmul 3 (G3 T P) else []))
      (vadd (E2 T P r) (vsmul 3 (GG T P)))) = true

instance : Decidable (Rel3 T P) := by unfold Rel3; infer_instance

end Tables3

/-- A cubic `c₀ + c₁q + c₂q² + c₃q³` that is nonnegative at every integer `q ≥ 0`: `c₀ ≥ 0` and
the coefficients of the shift `q = q' + 1` are `≥ 0`, all of norm `≤ M`. -/
def CubOK (Lb Ub : ℕ → ℤ) (M : ℤ) (c0 c1' c2 c3 : V) : Prop :=
  (0 ≤ posA Lb Ub c0 0 ∧ nrmA c0 ≤ M) ∧
  (0 ≤ posA Lb Ub (vadd (vadd (vadd c0 c1') c2) c3) 0 ∧
    nrmA (vadd (vadd (vadd c0 c1') c2) c3) ≤ M) ∧
  (0 ≤ posA Lb Ub (vadd (vadd c1' (vsmul 2 c2)) (vsmul 3 c3)) 0 ∧
    nrmA (vadd (vadd c1' (vsmul 2 c2)) (vsmul 3 c3)) ≤ M) ∧
  (0 ≤ posA Lb Ub (vadd c2 (vsmul 3 c3)) 0 ∧ nrmA (vadd c2 (vsmul 3 c3)) ≤ M) ∧
  (0 ≤ posA Lb Ub c3 0 ∧ nrmA c3 ≤ M)

instance (Lb Ub : ℕ → ℤ) (M : ℤ) (c0 c1' c2 c3 : V) : Decidable (CubOK Lb Ub M c0 c1' c2 c3) := by
  unfold CubOK; infer_instance

/-- The order-three Bernstein conditions. -/
def Pos3 (T : ℕ → V) (P : ℕ) (Lb Ub : ℕ → ℤ) (M : ℤ) : Prop :=
  ∀ r < P, CubOK Lb Ub M (TF T P r) (E1 T P r) (E2 T P r) (G3 T P) ∧
    CubOK Lb Ub M (vadd (TF T P r) (TD T P r)) (vadd (E1 T P r) (E T P r))
      (vadd (E2 T P r) (GG T P)) (G3 T P) ∧
    CubOK Lb Ub M (vadd (vadd (TF T P r) (vsmul 2 (TD T P r))) (TC T P r))
      (vadd (vadd (E1 T P r) (vsmul 2 (E T P r))) (c1 T P))
      (vadd (E2 T P r) (vsmul 2 (GG T P))) (G3 T P)

instance (T : ℕ → V) (P : ℕ) (Lb Ub : ℕ → ℤ) (M : ℤ) : Decidable (Pos3 T P Lb Ub M) := by
  unfold Pos3; infer_instance

lemma rel3_real {β : ℕ → ℝ} {T : ℕ → V} {P : ℕ} (h : Rel3 T P) :
    evA β (TF T P 0) 0 = 0 ∧ ∀ r < P,
    (evA β (TF T P ((r + 1) % P)) 0 + (if r + 1 = P then evA β (E1 T P ((r + 1) % P)) 0 +
        evA β (E2 T P ((r + 1) % P)) 0 + evA β (G3 T P) 0 else 0) =
      evA β (TF T P r) 0 + 3 * evA β (TD T P r) 0 + 3 * evA β (TC T P r) 0 +
        evA β (TA T P r) 0) ∧
    (evA β (E1 T P ((r + 1) % P)) 0 + (if r + 1 = P then 2 * evA β (E2 T P ((r + 1) % P)) 0 +
        3 * evA β (G3 T P) 0 else 0) =
      evA β (E1 T P r) 0 + 3 * evA β (E T P r) 0 + 3 * evA β (c1 T P) 0) ∧
    (evA β (E2 T P ((r + 1) % P)) 0 + (if r + 1 = P then 3 * evA β (G3 T P) 0 else 0) =
      evA β (E2 T P r) 0 + 3 * evA β (GG T P) 0) := by
  obtain ⟨h0, hr⟩ := h
  have hif : ∀ (b : Prop) [Decidable b] (v : V),
      evA β (if b then v else []) 0 = if b then evA β v 0 else 0 := fun b _ v => by
    split_ifs <;> simp [evA]
  refine ⟨zero_of_Zr h0, fun r hr' => ?_⟩
  obtain ⟨a, b, c⟩ := hr r hr'
  refine ⟨?_, ?_, ?_⟩
  · have := eq_of_Zr (β := β) a
    simp only [evA_vadd, evA_vsmul, hif, X3] at this
    split_ifs at this ⊢ <;> push_cast at this <;> linarith
  · have := eq_of_Zr (β := β) b
    simp only [evA_vadd, evA_vsmul, hif] at this
    split_ifs at this ⊢ <;> push_cast at this <;> linarith
  · have := eq_of_Zr (β := β) c
    simp only [evA_vadd, evA_vsmul, hif] at this
    split_ifs at this ⊢ <;> push_cast at this <;> linarith

section Moments3
variable {β : ℕ → ℝ} {P : ℕ}

lemma S3_eq (hP : 0 < P) {TA' TC' TD' E' TF' E1' E2' : ℕ → V} {c G G3' : V}
    (hA : ∀ n, AF f n = evA β (TA' (n % P)) 0)
    (hS1 : ∀ n, S1 f n = evA β (TC' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β c 0)
    (hS2 : ∀ n, S2 f n = evA β (TD' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β G 0)
    (hF0 : evA β (TF' 0) 0 = 0)
    (hF : ∀ r < P,
      (evA β (TF' ((r + 1) % P)) 0 + (if r + 1 = P then evA β (E1' ((r + 1) % P)) 0 +
          evA β (E2' ((r + 1) % P)) 0 + evA β G3' 0 else 0) =
        evA β (TF' r) 0 + 3 * evA β (TD' r) 0 + 3 * evA β (TC' r) 0 + evA β (TA' r) 0) ∧
      (evA β (E1' ((r + 1) % P)) 0 + (if r + 1 = P then 2 * evA β (E2' ((r + 1) % P)) 0 +
          3 * evA β G3' 0 else 0) =
        evA β (E1' r) 0 + 3 * evA β (E' r) 0 + 3 * evA β c 0) ∧
      (evA β (E2' ((r + 1) % P)) 0 + (if r + 1 = P then 3 * evA β G3' 0 else 0) =
        evA β (E2' r) 0 + 3 * evA β G 0)) (n : ℕ) :
    S3 f n = evA β (TF' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E1' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β (E2' (n % P)) 0 + ((n / P : ℕ) : ℝ) ^ 3 * evA β G3' 0 := by
  induction n with
  | zero => simp [S3, hF0]
  | succ n ih =>
    rw [S3_succ, ih, hS2, hS1, hA]
    obtain ⟨h0, h1, h2⟩ := hF (n % P) (Nat.mod_lt _ hP)
    rw [Nat.mod_add_mod] at h0 h1 h2
    by_cases hw : n % P + 1 = P
    · obtain ⟨e1, e2⟩ := (step_mod hP n).1 hw
      rw [if_pos hw, e1] at h0 h1 h2
      rw [e1, e2]; push_cast
      linear_combination -(h0 + ((n / P : ℕ) : ℝ) * h1 + ((n / P : ℕ) : ℝ) ^ 2 * h2)
    · obtain ⟨e1, e2⟩ := (step_mod hP n).2 hw
      rw [if_neg hw, e1] at h0 h1 h2
      rw [e1, e2]
      linear_combination -(h0 + ((n / P : ℕ) : ℝ) * h1 + ((n / P : ℕ) : ℝ) ^ 2 * h2)

end Moments3

section Bounds3
variable {β : ℕ → ℝ} {Lb Ub : ℕ → ℤ} {D : ℝ}

lemma cub_bounds (hβ : ∀ i, |β i| ≤ 1) (hD : 0 < D)
    (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D) {M : ℤ} {c0 c1' c2 c3 : V}
    (h : CubOK Lb Ub M c0 c1' c2 c3) (q : ℕ) {n : ℝ} (hqn : (q : ℝ) ≤ n) :
    0 ≤ evA β c0 0 + q * evA β c1' 0 + (q : ℝ) ^ 2 * evA β c2 0 + (q : ℝ) ^ 3 * evA β c3 0 ∧
      evA β c0 0 + q * evA β c1' 0 + (q : ℝ) ^ 2 * evA β c2 0 + (q : ℝ) ^ 3 * evA β c3 0 ≤
        4 * M * (n + 1) ^ 3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have nn : ∀ {X : V}, (0 ≤ posA Lb Ub X 0 ∧ nrmA X ≤ M) → 0 ≤ evA β X 0 ∧ evA β X 0 ≤ M :=
    fun hX => ⟨ev_nonneg hD hb hX.1, (evA_le_nrm β hβ _ 0).trans (by exact_mod_cast hX.2)⟩
  obtain ⟨a0, a1⟩ := nn h0
  obtain ⟨s0, s0'⟩ := nn h1
  obtain ⟨s1, s1'⟩ := nn h2
  obtain ⟨s2, s2'⟩ := nn h3
  obtain ⟨s3, s3'⟩ := nn h4
  simp only [evA_vadd, evA_vsmul] at s0 s0' s1 s1' s2 s2'
  push_cast at s1 s1' s2 s2'
  have hM : (0 : ℝ) ≤ M := a0.trans a1
  have hn0 : (0 : ℝ) ≤ n := (Nat.cast_nonneg q).trans hqn
  have hn1 : (1 : ℝ) ≤ n + 1 := by linarith
  have k1 : n + 1 ≤ (n + 1) ^ 3 := le_self_pow₀ hn1 (by norm_num)
  have k2 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := pow_le_pow_right₀ hn1 (by norm_num)
  have k0 : (1 : ℝ) ≤ (n + 1) ^ 3 := one_le_pow₀ hn1
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp only [Nat.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact ⟨a0, by nlinarith⟩
  set s : ℝ := (q : ℝ) - 1 with hs
  have hs0 : 0 ≤ s := by rw [hs]; have : (1 : ℝ) ≤ q := by exact_mod_cast hq
                         linarith
  have hsn : s ≤ n + 1 := by rw [hs]; linarith
  have hq' : (q : ℝ) = s + 1 := by rw [hs]; ring
  have eqn : evA β c0 0 + q * evA β c1' 0 + (q : ℝ) ^ 2 * evA β c2 0 + (q : ℝ) ^ 3 * evA β c3 0 =
      (evA β c0 0 + evA β c1' 0 + evA β c2 0 + evA β c3 0) +
      (evA β c1' 0 + 2 * evA β c2 0 + 3 * evA β c3 0) * s +
      (evA β c2 0 + 3 * evA β c3 0) * s ^ 2 + evA β c3 0 * s ^ 3 := by
    rw [hq']; ring
  rw [eqn]
  have t1 : s ≤ (n + 1) ^ 3 := hsn.trans k1
  have t2 : s ^ 2 ≤ (n + 1) ^ 3 := (pow_le_pow_left₀ hs0 hsn 2).trans k2
  have t3 : s ^ 3 ≤ (n + 1) ^ 3 := pow_le_pow_left₀ hs0 hsn 3
  constructor
  · have := mul_nonneg s1 hs0
    have := mul_nonneg s2 (pow_nonneg hs0 2)
    have := mul_nonneg s3 (pow_nonneg hs0 3)
    linarith
  · have u0 := mul_le_mul s0' k0 zero_le_one hM
    have u1 := mul_le_mul s1' t1 hs0 hM
    have u2 := mul_le_mul s2' t2 (pow_nonneg hs0 2) hM
    have u3 := mul_le_mul s3' t3 (pow_nonneg hs0 3) hM
    linarith

lemma H3_bounds {P : ℕ} (hβ : ∀ i, |β i| ≤ 1) (hD : 0 < D)
    (hb : ∀ i, (Lb i : ℝ) / D ≤ β i ∧ β i ≤ Ub i / D)
    {TC' TD' E' TF' E1' E2' : ℕ → V} {c G G3' : V} {M : ℤ}
    (hS1 : ∀ n, S1 f n = evA β (TC' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β c 0)
    (hS2 : ∀ n, S2 f n = evA β (TD' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β G 0)
    (hS3 : ∀ n, S3 f n = evA β (TF' (n % P)) 0 + ((n / P : ℕ) : ℝ) * evA β (E1' (n % P)) 0 +
      ((n / P : ℕ) : ℝ) ^ 2 * evA β (E2' (n % P)) 0 + ((n / P : ℕ) : ℝ) ^ 3 * evA β G3' 0)
    (hP : 0 < P)
    (hpos : ∀ r < P, CubOK Lb Ub M (TF' r) (E1' r) (E2' r) G3' ∧
      CubOK Lb Ub M (vadd (TF' r) (TD' r)) (vadd (E1' r) (E' r)) (vadd (E2' r) G) G3' ∧
      CubOK Lb Ub M (vadd (vadd (TF' r) (vsmul 2 (TD' r))) (TC' r))
        (vadd (vadd (E1' r) (vsmul 2 (E' r))) c) (vadd (E2' r) (vsmul 2 G)) G3')
    (v : ℝ) : 0 ≤ H3 f v ∧ H3 f v ≤ 108 * M * Real.exp (3 * v) := by
  have hdiv : ∀ n : ℕ, ((n / P : ℕ) : ℝ) ≤ n := fun n => by exact_mod_cast Nat.div_le_self n P
  have ha : ∀ n : ℕ, 0 ≤ S3 f n ∧ S3 f n ≤ 4 * M * ((n : ℝ) + 1) ^ 3 := fun n => by
    have := cub_bounds hβ hD hb (hpos (n % P) (Nat.mod_lt _ hP)).1 (n / P) (hdiv n)
    rw [hS3]; exact this
  have hb1 : ∀ n : ℕ, 0 ≤ S3 f n + S2 f n ∧ S3 f n + S2 f n ≤ 4 * M * ((n : ℝ) + 1) ^ 3 :=
    fun n => by
    have := cub_bounds hβ hD hb (hpos (n % P) (Nat.mod_lt _ hP)).2.1 (n / P) (hdiv n)
    simp only [evA_vadd] at this
    rw [hS3, hS2]
    constructor <;> linarith [this.1, this.2]
  have hb2 : ∀ n : ℕ, 0 ≤ S3 f n + 2 * S2 f n + S1 f n ∧
      S3 f n + 2 * S2 f n + S1 f n ≤ 4 * M * ((n : ℝ) + 1) ^ 3 := fun n => by
    have := cub_bounds hβ hD hb (hpos (n % P) (Nat.mod_lt _ hP)).2.2 (n / P) (hdiv n)
    simp only [evA_vadd, evA_vsmul] at this
    push_cast at this
    rw [hS3, hS2, hS1]
    constructor <;> linarith [this.1, this.2]
  have hM0 : (0 : ℝ) ≤ M := by
    obtain ⟨-, -, -, -, h4⟩ := (hpos 0 hP).1
    exact (ev_nonneg hD hb h4.1).trans ((evA_le_nrm β hβ _ 0).trans (by exact_mod_cast h4.2))
  set n := ⌊Real.exp v⌋₊ with hn
  set θ := Real.exp v - n with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith [Nat.floor_le (Real.exp_pos v).le]
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [Nat.lt_floor_add_one (Real.exp v)]
  rw [H3_formula]
  rcases Nat.eq_zero_or_pos n with hn0 | hnp
  · have : S3 f n = 0 ∧ S2 f n = 0 ∧ S1 f n = 0 ∧ AF f n = 0 := by
      rw [hn0]; simp [S3, S2, S1, AF]
    rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
    simp only [mul_zero, add_zero, le_refl, true_and]
    positivity
  obtain ⟨a0, a1⟩ := ha n
  obtain ⟨b0, b1⟩ := hb1 n
  obtain ⟨c0, c1'⟩ := hb2 n
  obtain ⟨d0, d1⟩ := ha (n + 1)
  rw [S3_succ] at d0 d1
  push_cast at d1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnp
  have hnx : (n : ℝ) ≤ Real.exp v := Nat.floor_le (Real.exp_pos v).le
  set U : ℝ := 4 * M * ((n : ℝ) + 1 + 1) ^ 3 with hUdef
  have hbig : U ≤ 108 * M * Real.exp (3 * v) := by
    rw [hUdef, exp_three_mul]
    have h3 : (n : ℝ) + 1 + 1 ≤ 3 * Real.exp v := by linarith
    have : ((n : ℝ) + 1 + 1) ^ 3 ≤ (3 * Real.exp v) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h3 3
    nlinarith
  have hU : 4 * M * ((n : ℝ) + 1) ^ 3 ≤ U :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)
  have hbern : S3 f n + 3 * θ * S2 f n + 3 * θ ^ 2 * S1 f n + θ ^ 3 * AF f n =
      S3 f n * (1 - θ) ^ 3 + (S3 f n + S2 f n) * (3 * θ * (1 - θ) ^ 2) +
        (S3 f n + 2 * S2 f n + S1 f n) * (3 * θ ^ 2 * (1 - θ)) +
        (S3 f n + 3 * S2 f n + 3 * S1 f n + AF f n) * θ ^ 3 := by ring
  rw [hbern]
  have p1 : 0 ≤ (1 - θ) ^ 3 := pow_nonneg (by linarith) 3
  have p2 : 0 ≤ 3 * θ * (1 - θ) ^ 2 := by positivity
  have p3 : 0 ≤ 3 * θ ^ 2 * (1 - θ) := mul_nonneg (by positivity) (by linarith)
  have p4 : 0 ≤ θ ^ 3 := pow_nonneg hθ0 3
  have hsumU : U * (1 - θ) ^ 3 + U * (3 * θ * (1 - θ) ^ 2) + U * (3 * θ ^ 2 * (1 - θ)) +
      U * θ ^ 3 = U := by ring
  constructor
  · nlinarith [mul_nonneg a0 p1, mul_nonneg b0 p2, mul_nonneg c0 p3, mul_nonneg d0 p4]
  · have := mul_le_mul_of_nonneg_right (a1.trans hU) p1
    have := mul_le_mul_of_nonneg_right (b1.trans hU) p2
    have := mul_le_mul_of_nonneg_right (c1'.trans hU) p3
    have := mul_le_mul_of_nonneg_right d1 p4
    linarith

end Bounds3

/-! ### The order-three certificate theorem -/

theorem LFunction_ne_zero_of_cert3 {q m : ℕ} [NeZero q] (hm4 : m % 4 = 0) (hm : m ≠ 0)
    (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    {r : ℕ} {D : ℤ} (hD : 0 < D) {cs : List (ℤ × ℤ × List (ℤ × ℤ))} (hcs : BndOK m r D cs)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {ea j : ℕ}
    (he : χ (-1) = ζ m ^ (m / 2 * ea)) (hu : χ 5 = ζ m ^ j) {t : ℕ} {M : ℤ}
    (ht : t < m / 4 ∨ (3 * (m / 4) < t ∧ t < m))
    (hrel : Rel (Tv m aI bI ea j t) q) (hrel3 : Rel3 (Tv m aI bI ea j t) q)
    (hpos : Pos3 (Tv m aI bI ea j t) q (LbF cs D) (UbF cs D) M)
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 := by
  have hP : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hb := bnd_sound hm hD hcs
  set T := Tv m aI bI ea j t
  have hf' : ∀ k, (fun k : ℕ => (ζ m ^ t * χ k).re) k = evA (β m) (T (k % q)) 0 :=
    fun k => hf hm4 hm aI bI hres heven hhalf χ he hu t k
  obtain ⟨hA0, hA, hC0, hC, hD0, hDs⟩ := rel_real (β := β m) hrel
  obtain ⟨hF0, hFs⟩ := rel3_real (β := β m) hrel3
  have hS0 := AF_eq hP hf' hA0 hA
  have hS1 := S1_eq hP hS0 hC0 hC
  have hS2 := S2_eq hP hS0 hS1 hD0 hDs
  have hS3 := S3_eq hP hS0 hS1 hS2 hF0 hFs
  have hH := H3_bounds (β_abs m) hD' hb hS1 hS2 hS3 hP hpos
  exact LFunction_ne_zero_of_rot_riesz3 χ hχ (ζ m ^ t)
    (by rw [norm_pow, ζ_norm hm, one_pow]) (ζ_pow_re_pos hm4 hm ht) hH hx

/-- One character passes at order three. -/
def CharOK3 (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (ea j t : ℕ) (M : ℤ) : Prop :=
  (t < m / 4 ∨ (3 * (m / 4) < t ∧ t < m)) ∧ Rel (Tv m aI bI ea j t) q ∧
    Rel3 (Tv m aI bI ea j t) q ∧ Pos3 (Tv m aI bI ea j t) q (LbF cs D) (UbF cs D) M

instance (q m : ℕ) (aI bI : ℕ → ℕ) (cs : List (ℤ × ℤ × List (ℤ × ℤ))) (D : ℤ)
    (ea j t : ℕ) (M : ℤ) : Decidable (CharOK3 q m aI bI cs D ea j t M) := by
  unfold CharOK3; infer_instance

theorem LFunction_ne_zero_of_charOK3 {q m : ℕ} [NeZero q] (hm4 : m % 4 = 0) (hm : m ≠ 0)
    (aI bI : ℕ → ℕ)
    (hres : ∀ r < q, r % 2 = 1 → ((r : ℕ) : ZMod q) = (-1) ^ aI r * 5 ^ bI r)
    (heven : ∀ r < q, r % 2 = 0 → ((r : ℕ) : ZMod q) * ((q / 2 : ℕ) : ZMod q) = 0)
    (hhalf : ((q / 2 : ℕ) : ZMod q) ≠ 0)
    {r : ℕ} {D : ℤ} (hD : 0 < D) {cs : List (ℤ × ℤ × List (ℤ × ℤ))} (hcs : BndOK m r D cs)
    {ea j t : ℕ} {M : ℤ} (hok : CharOK3 q m aI bI cs D ea j t M)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (he : χ (-1) = ζ m ^ (m / 2 * ea)) (hu : χ 5 = ζ m ^ j)
    {x : ℝ} (hx : 0 < x) : LFunction χ x ≠ 0 :=
  LFunction_ne_zero_of_cert3 hm4 hm aI bI hres heven hhalf hD hcs χ hχ he hu hok.1 hok.2.1
    hok.2.2.1 hok.2.2.2 hx

end

end AegisOmega.ThreeR
