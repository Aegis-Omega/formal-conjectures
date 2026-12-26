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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

/-
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (Apache-2.0).
Adapted with changes from Levent Alpöge's proof, Anthropic readable edition,
grh/src at 72fead102f663d5c7a407964a13dc0cf9d977207.
* Lib/Analytic/PrimeNumberTheorem/Tauberian.lean,
  New.eventually_abs_le_inv_pow_of_transform
* New/Reduction/Zeros/PrimeNumberTheorem.lean,
  New.eventually_abs_primeRemainder_le

This adaptation allows the exponent to grow with the evaluation point and
bounds all multipliers in the stated logarithmic window at the same threshold.
-/
public import FormalConjecturesUtil.AegisQ20.AegisPlacesV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A uniform tail estimate for the smoothed prime remainder

The order of the Taylor coefficient depends on the evaluation point.
We verify both growth conditions before taking the ceiling of the logarithm.
-/
namespace AegisOmega.Discrete.Lift
open New Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

/-- A single threshold handles all degrees up to one plus the logarithm. -/
private lemma growing_degree_bounds (A : ℕ) :
    ∀ᶠ u : ℝ in atTop, ∀ B : ℕ, (B : ℝ) ≤ u.log + 1 →
      ((2 * B + 5 : ℕ) * u.log) ^ (2 * A) ≤ u ∧
      u ^ (3 * B + 7) ≤ rexp (√u / 2) := by
  have hsq : (fun u : ℝ => 26 * u.log ^ 2) =o[atTop] fun u => √u := by
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left 26
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ), hsq.eventuallyLE,
    eventually_log_pow_le_and_pow_le_exp_sqrt 3 (2 * A) 0]
    with u hlog hu hsq' hpow B hB
  have hlog' := zero_le_one.trans hlog
  have h₁ : ((2 * B + 5 : ℕ) : ℝ) ≤ 9 * u.log := by
    push_cast
    linarith only [hB, hlog]
  have h₂ : ((3 * B + 7 : ℕ) : ℝ) ≤ 13 * u.log := by
    push_cast
    linarith only [hB, hlog]
  constructor
  · have hl : (2 * B + 5 : ℕ) * u.log ≤ (3 * u.log) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hlog']
    exact (pow_le_pow_left₀ (by positivity) hl (2 * A)).trans
      (by rw [← pow_mul]; exact hpow.1)
  · have hs : 26 * u.log ^ 2 ≤ √u := by
      simpa only [Real.norm_of_nonneg (show 0 ≤ 26 * u.log ^ 2 by positivity),
        Real.norm_of_nonneg (Real.sqrt_nonneg u)] using hsq'
    calc
      u ^ (3 * B + 7) = rexp ((3 * B + 7 : ℕ) * u.log) := by
        rw [Real.exp_nat_mul, Real.exp_log hu]
      _ ≤ rexp (√u / 2) := Real.exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right h₂ hlog', hs])

/-- The Tauberian estimate with degree chosen separately at each point. -/
private lemma moving_transform_bound {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ} (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ ⌈u.log⌉₊ := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  obtain ⟨C, hC⟩ := eventually_atTop.mp hF
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop C, eventually_ge_atTop (2 * L + 8),
    growing_degree_bounds A] with u hu_log hu_C hu_large hdeg
  let B : ℕ := ⌈u.log⌉₊
  obtain ⟨h_log_pow_le, h_pow_le_exp⟩ :=
    hdeg B (Nat.ceil_lt_add_one (zero_le_one.trans hu_log)).le
  set l : ℝ := (2 * B + 5 : ℕ) * u.log with l_def
  have hll : u.log ≤ l := le_mul_of_one_le_left (zero_le_one.trans hu_log)
    (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) B])
  have hl_one := hu_log.trans hll
  have hF_region := hC l (hu_C.trans hll)
  have hu_one : 1 ≤ u := by linarith
  have hu_pos : 0 < u := one_pos.trans_le hu_one
  let k : ℕ := ⌊u ^ (2 * B + 4)⌋₊
  have hk_ge : u ^ (2 * B + 4) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  have hk_le : (k : ℝ) ≤ u ^ (2 * B + 4) := Nat.floor_le (by positivity)
  let H : ℝ := (k + 1) / u
  have hH_gt : 1 < H :=
    (one_lt_div hu_pos).2 ((lt_self_pow₀ (by linarith) (by omega)).trans_le hk_ge)
  have hH_le : H ≤ 2 * u ^ (2 * B + 4) :=
    (div_le_self (by positivity) hu_one).trans (by linarith [one_le_pow₀ hu_one (n := 2 * B + 4)])
  let η : ℝ := 1 / l ^ A
  have hη_le : η ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hl_one)
  let coeff : ℂ := (-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)
  -- As `u ≥ 8`, the factor `u` absorbs the numerical constants below.
  have h_const_mul_le : 8 * u ^ (2 * B + 4) ≤ u * u ^ (2 * B + 4) := by nlinarith
  have h_close : ‖coeff - R u‖ ≤ 2 * L / u ^ (B + 1) :=
    calc ‖coeff - R u‖ ≤ L * (1 / u ^ (B + 1) + u ^ 2 / (k + 1) / (1 / u ^ (B + 1))) :=
          norm_taylorCoeff_transform_sub_le_of_lipschitz hR
            (fun x hx y hy ↦ abs_sub_le_of_unit_steps h_lip hx hy) Φ_eq hu_pos (by positivity)
            rfl hH_gt
      _ ≤ L * (1 / u ^ (B + 1) + u ^ 2 / u ^ (2 * B + 4) / (1 / u ^ (B + 1))) := by gcongr
      _ = 2 * L / u ^ (B + 1) := by field
  have h_disc (s : ℂ) (hs : s ∈ closedBall (1 + H : ℂ) (H + η)) :
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A := by
    obtain ⟨h_re, h_norm⟩ := one_sub_le_re_and_norm_le_of_mem_closedBall (by positivity) hs
    refine hF_region s h_re (h_norm.trans ?_)
    rw [l_def, Real.exp_nat_mul, Real.exp_log hu_pos, pow_succ']
    linarith
  have h_small : ‖coeff‖ ≤ 1 / u ^ (B + 1) :=
    norm_taylorCoeff_dslope_le_inv_pow hu_pos hl_one rfl hH_gt (by linarith) h_log_pow_le
      h_pow_le_exp h_disc
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ 1 / u ^ (B + 1) + 2 * L / u ^ (B + 1) := norm_sub_le_of_le h_small h_close
    _ = (1 + 2 * L) / u / u ^ B := by field
    _ ≤ 1 / u ^ B := by grw [(div_le_one hu_pos).2 (by linarith : 1 + 2 * L ≤ u)]

/-- Uniformity in the multiplier holds for each fixed pair of moduli. -/
theorem uniform_tail {d q : ℕ} [Fact d.Prime] [NeZero q] (hd : d ≠ 2) (hc : q.Coprime d) :
    ∀ᶠ v : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → Real.log x ≤ (Real.log v)^2 →
      x * |New.primeRemainder d q (Real.exp v)| ≤ 1 := by
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainder hd hc hs, ofReal_re_logDerivMean_one hd hc]
  have h_bound : ∀ᶠ v : ℝ in atTop,
      |primeRemainder d q (rexp v)| ≤ 1 / v ^ ⌈v.log⌉₊ :=
    moving_transform_bound (by fun_prop [primeRemainder, lambdaKSum])
      (fun u v ↦ abs_primeRemainder_exp_sub_le) h_transform eventually_norm_logDerivMean_div_le
  filter_upwards [h_bound, eventually_ge_atTop (1 : ℝ)] with v hv hv₁ x hx hlog
  have hv_pos := zero_lt_one.trans_le hv₁
  have hpow : x ≤ v ^ ⌈v.log⌉₊ := by
    calc
      x = rexp (Real.log x) := (Real.exp_log (zero_lt_one.trans_le hx)).symm
      _ ≤ rexp ((⌈v.log⌉₊ : ℝ) * v.log) := by
        apply Real.exp_le_exp.mpr
        rw [pow_two] at hlog
        exact hlog.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Real.log_nonneg hv₁))
      _ = v ^ ⌈v.log⌉₊ := by rw [Real.exp_nat_mul, Real.exp_log hv_pos]
  apply (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hx)).trans
  rw [← mul_div_assoc, mul_one]
  exact (div_le_one (by positivity)).mpr hpow

#print axioms uniform_tail
end
end AegisOmega.Discrete.Lift
