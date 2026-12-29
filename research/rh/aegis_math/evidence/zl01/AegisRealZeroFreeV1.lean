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


import AegisGqLaplaceV1

/-!
# ZL-12a: nonnegative partial sums exclude real zeros (AEGIS-independent)

Let `χ ≠ 1` be a Dirichlet character with real values whose partial sums
`S(n) = ∑_{k ≤ n} χ(k)` are nonnegative and bounded. For `Re s > 1`, Abel summation gives
`L(s, χ) = s ∫_{v>0} S(e^v) e^{-sv} dv = s · Lap g 0 s` with `g v = S(e^v) ≥ 0`. Both sides are
analytic on `Re s > 0` (Mathlib; ZL-06 `hasDerivAt_Lap`), so they agree there, and for real
`x > 0` the right side is `x` times a positive integral. Hence `L(x, χ) ≠ 0` for all real `x > 0`.
-/

namespace AegisOmega.RealZeroFree
open Complex Set MeasureTheory Filter Topology DirichletCharacter
open AegisOmega.IntegralLandau
noncomputable section

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- Real partial sum `g v = ∑_{k ≤ e^v} Re χ(k)`. -/
def g (v : ℝ) : ℝ := ∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (χ k).re

omit [NeZero N] in
lemma measurable_g : Measurable (g χ) :=
  (measurable_from_nat (f := fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, (χ k).re)).comp
    (Nat.measurable_floor.comp Real.measurable_exp)

variable {χ}

omit [NeZero N] in
lemma integrable_g {B : ℝ} (hB : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (χ k).re ≤ B)
    (h0 : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, (χ k).re) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun v => g χ v * Real.exp (-(σ * v))) (Ioi 0) := by
  have hi := (exp_neg_integrableOn_Ioi 0 hσ).const_mul B
  refine hi.mono' ((measurable_g χ).mul (by fun_prop)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ => ?_)
  have hgv : 0 ≤ g χ v := h0 _
  have hle : g χ v * Real.exp (-σ * v) ≤ B * Real.exp (-σ * v) :=
    mul_le_mul_of_nonneg_right (hB _) (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgv (Real.exp_pos _).le), ← neg_mul]
  exact hle

/-- Abel summation: `L(s, χ) = s · Lap g 0 s` for `Re s > 1`. -/
lemma LFunction_eq_Lap (him : ∀ n : ℕ, (χ n).im = 0) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s = s * Lap (g χ) 0 s := by
  rw [LFunction_eq_LSeries χ hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(χ k : ℂ)‖) =O[atTop] fun n => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n, (1:ℝ) := Finset.sum_le_sum fun k _ => norm_le_one χ _
      _ = n := by simp
  rw [LSeries_eq_mul_integral' (fun n => χ n) zero_le_one hs hO]
  congr 1
  have hcv := integral_comp_exp_Ioi
    (fun t : ℝ => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (χ k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hcv
  rw [← hcv, Lap]
  refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
  simp only [Complex.real_smul, AegisOmega.GqAnalytic.cpow_exp, g, pow_zero, one_mul]
  have hsum : (∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (χ k : ℂ)) =
      ((∑ k ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, (χ k).re : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun k _ => (Complex.ext (by simp) (by simp [him k])).symm
  rw [hsum, Complex.ofReal_exp, mul_comm (cexp _), mul_assoc, ← Complex.exp_add]
  congr 2; ring

omit [NeZero N] in
/-- `Lap g 0` is analytic on `Re s > 0`. -/
lemma analyticOnNhd_Lap {B : ℝ} (hB : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (χ k).re ≤ B)
    (h0 : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, (χ k).re) :
    AnalyticOnNhd ℂ (Lap (g χ) 0) {s : ℂ | 0 < s.re} := by
  have hg : ∀ v, 0 ≤ g χ v := fun v => h0 _
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hopen
  exact (hasDerivAt_Lap hg (measurable_g χ) (fun σ hσ => integrable_g hB h0 hσ) 0
    hz).differentiableAt.differentiableWithinAt

/-- **ZL-12a.** Nonnegative bounded real partial sums: `L(x, χ) ≠ 0` for every real `x > 0`. -/
theorem LFunction_ofReal_ne_zero (hχ : χ ≠ 1) (him : ∀ n : ℕ, (χ n).im = 0) {B : ℝ}
    (hB : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (χ k).re ≤ B)
    (h0 : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, (χ k).re) {x : ℝ} (hx : 0 < x) :
    LFunction χ x ≠ 0 := by
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (LFunction χ) U := fun z _ =>
    (differentiable_LFunction hχ).analyticAt z
  have hgL : AnalyticOnNhd ℂ (fun s => s * Lap (g χ) 0 s) U := fun z hz =>
    analyticAt_id.mul (analyticOnNhd_Lap hB h0 z hz)
  have h2 : (2:ℂ) ∈ U := by simp [U]
  have hev : LFunction χ =ᶠ[𝓝 (2:ℂ)] fun s => s * Lap (g χ) 0 s := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem this fun s hs => LFunction_eq_Lap him hs
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hgL hU h2 hev
  have hxU : (x : ℂ) ∈ U := by simp [U, hx]
  rw [heq hxU]
  refine mul_ne_zero (by exact_mod_cast hx.ne') ?_
  have hreal := Lap_real (g χ) 0 x
  simp only [pow_zero, one_mul] at hreal
  rw [hreal, Complex.ofReal_ne_zero]
  refine ne_of_gt ?_
  have hint := integrable_g hB h0 hx
  refine (setIntegral_pos_iff_support_of_nonneg_ae (f := fun v => g χ v * Real.exp (-(x * v)))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v _ =>
      (mul_nonneg (h0 _) (Real.exp_pos _).le : 0 ≤ g χ v * Real.exp (-(x * v))))) hint).2 ?_
  have hsub : Ioo 0 (Real.log 2) ⊆ Function.support (fun v => g χ v * Real.exp (-(x * v))) ∩ Ioi 0 := by
    intro v hv
    refine ⟨?_, hv.1⟩
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp hv.1.le
    have h2 : Real.exp v < 2 := by
      have := Real.exp_lt_exp.2 hv.2; rwa [Real.exp_log two_pos] at this
    have hfl : ⌊Real.exp v⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
    simp only [Function.mem_support, g, hfl, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      map_one, one_re, one_mul]
    exact (Real.exp_pos _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)

end

end AegisOmega.RealZeroFree
