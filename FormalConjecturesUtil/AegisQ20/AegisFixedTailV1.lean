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
Adapted from AEGIS1912/extensions/AegisUniformTailV1.lean at 8db0e426
and Levent Alpöge's grh-lean, readable edition by Anthropic, PBC, Apache-2.0,
72fead102f663d5c7a407964a13dc0cf9d977207.
Modified 21 December 2026, with FixedRegion.tenth at the smaller secondary cutoff.
Keep the multiplier and the target remainder unchanged.
-/
public import FormalConjecturesUtil.AegisQ20.AegisPlacesV1
public import FormalConjecturesUtil.AegisQ20.AegisFixedRegionV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! # The Taylor estimate at the requested multiplier -/
namespace AegisOmega.FixedRegion
open New Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

/-- Separate the zero-free width from the upper bound on the transform. -/
theorem region {d q : ℕ} [Fact d.Prime] [NeZero q] : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 10 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 11 := by
  set N : ℝ := (Fintype.card (DirichletCharacter ℂ q) : ℝ)
  have h_char : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 10 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL ψ s ≠ 0 ∧ ‖logDeriv (entireL ψ) s‖ ≤ 2 * l ^ 10 :=
    eventually_all.2 tenth
  have h_twist : ∀ᶠ l : ℝ in atTop, ∀ (ψ : DirichletCharacter ℂ q) (s : ℂ),
      1 - 1 / l ^ 10 ≤ s.re → ‖s‖ ≤ rexp l →
        entireL (quadTwist ψ d) s ≠ 0 ∧ ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ 2 * l ^ 10 :=
    eventually_all.2 fun ψ ↦ tenth (quadTwist ψ d)
  filter_upwards [h_char, h_twist, eventually_ge_atTop (8 * N + 2)]
    with l hl_char hl_twist hl s h_re h_norm
  have hl_two : 2 ≤ l := by linarith [show 0 ≤ N from Nat.cast_nonneg _]
  have hl_one : 1 ≤ l := one_le_two.trans hl_two
  have h_half : 1 / 2 ≤ s.re := by
    have h_pow : 2 ≤ l ^ 10 := hl_two.trans (le_self_pow₀ hl_one (by simp))
    linarith [one_div_le_one_div_of_le two_pos h_pow]
  obtain ⟨h_char_ne, h_char_le⟩ := forall_and.1 fun ψ ↦ hl_char ψ s h_re h_norm
  obtain ⟨h_twist_ne, h_twist_le⟩ := forall_and.1 fun ψ ↦ hl_twist ψ s h_re h_norm
  constructor
  · exact (analyticAt_logDerivMean h_char_ne h_twist_ne).differentiableAt.fun_div
      differentiableAt_id (ne_zero_of_re_pos (by linarith))
  · calc ‖logDerivMean d q s / s‖ ≤ (N * (2 * (2 * l ^ 10)) + 1) / (1 / 2) := by
          grw [norm_div, norm_logDerivMean_le h_char_le h_twist_le, ← re_le_norm s, ← h_half]
      _ ≤ (8 * N + 2) * l ^ 10 := by linarith [one_le_pow₀ hl_one (n := 10)]
      _ ≤ l ^ 11 := by grw [hl, pow_succ' l 10]

/-- The discount is u/(2 l^10), with the amplitude priced separately.
This keeps the analytic gain until the requested multiplier is known. -/
private lemma sharpened_taylor {F : ℂ → ℂ} {u l H : ℝ} {B k : ℕ}
    (hu : 0 < u) (hl : 1 ≤ l)
    (hH_eq : H = (k + 1) / u) (hH : 1 < H) (hH_le : 4 * H ≤ u * u ^ (2 * B + 4))
    (hbudget : (2 * (((3 * B + 8 : ℕ) : ℝ) * u.log)) * l ^ 10 ≤ u)
    (hp : l ^ 11 ≤ u)
    (hF : ∀ s ∈ closedBall (1 + H : ℂ) (H + 1 / l ^ 10), DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ 11) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)‖ ≤ 1 / u ^ (B + 1) := by
  have hη_le : 1 / l ^ 10 ≤ H := by grw [← one_le_pow₀ hl, ← hH, div_one]
  have hlp : 0 < l := zero_lt_one.trans_le hl
  have hcost : l ^ 11 * l ^ 10 ≤ u^2 := by
    rw [sq]
    exact mul_le_mul hp ((pow_le_pow_right₀ hl (by norm_num : 10 ≤ 11)).trans hp)
      (by positivity) hu.le
  have hgain : u^(3*B+8) ≤ rexp ((k+1) * (1 / l^10 / (2 * H))) :=
    calc
      _ = rexp (((3*B+8:ℕ):ℝ)*u.log) := by rw [Real.exp_nat_mul,Real.exp_log hu]
      _ ≤ rexp (u / (2*l^10)) := by
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by positivity)]
        linarith only [hbudget]
      _ = _ := by rw [hH_eq]; congr 1; field
  calc
    _ ≤ 4 * l ^ 11 * H / (1 / l ^ 10) * rexp (-((k + 1) * (1 / l ^ 10 / (2 * H)))) :=
      norm_taylorCoeff_dslope_le (by positivity) hη_le hF k
    _ = (l ^ 11 * l ^ 10) * (4 * H) / rexp ((k + 1) * (1 / l ^ 10 / (2 * H))) := by
      rw [Real.exp_neg]
      field
    _ ≤ u ^ 2 * (u * u ^ (2 * B + 4)) / u ^ (3 * B + 8) := by
      grw [hcost,hH_le,← hgain]
    _ = 1 / u ^ (B + 1) := by field

/-- The Tauberian estimate with degree chosen separately at each point. -/
private lemma transform_at_fixed_degree {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ} (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 10 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ 11) :
    ∀ᶠ u : ℝ in atTop, ∀ B : ℕ,
      (2 * (((3 * B + 8 : ℕ):ℝ) * u.log)) * ((2 * B + 5 : ℕ) * u.log)^10 ≤ u →
      ((2 * B + 5 : ℕ) * u.log)^11 ≤ u → |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  obtain ⟨C, hC⟩ := eventually_atTop.mp hF
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop C, eventually_ge_atTop (2 * L + 8)] with u hu_log hu_C hu_large
  intro B h_budget h_cost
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
  let η : ℝ := 1 / l ^ 10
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
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ 11 := by
    obtain ⟨h_re, h_norm⟩ := one_sub_le_re_and_norm_le_of_mem_closedBall (by positivity) hs
    refine hF_region s h_re (h_norm.trans ?_)
    rw [l_def, Real.exp_nat_mul, Real.exp_log hu_pos, pow_succ']
    linarith
  have h_small : ‖coeff‖ ≤ 1 / u ^ (B + 1) :=
    sharpened_taylor hu_pos hl_one rfl hH_gt (by linarith) h_budget
      h_cost h_disc
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ 1 / u ^ (B + 1) + 2 * L / u ^ (B + 1) := norm_sub_le_of_le h_small h_close
    _ = (1 + 2 * L) / u / u ^ B := by field
    _ ≤ 1 / u ^ B := by grw [(div_le_one hu_pos).2 (by linarith : 1 + 2 * L ≤ u)]

/-- For the multiplier exp y it suffices to pay (3y)^11 in the
logarithm of the secondary cutoff. The threshold is independent of y. -/
theorem fixed_degree :
    ∀ᶠ v : ℝ in atTop, ∀ y : ℝ, 0 ≤ y → (3*y)^11 ≤ v →
      ∃ B : ℕ, y ≤ B * Real.log v ∧
        (2 * (((3 * B + 8 : ℕ) : ℝ) * Real.log v)) *
          (((2 * B + 5 : ℕ) : ℝ) * Real.log v)^10 ≤ v ∧
        (((2 * B + 5 : ℕ) : ℝ) * Real.log v)^11 ≤ v := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ((Real.tendsto_exp_div_pow_atTop 11).comp Real.tendsto_log_atTop).eventually_ge_atTop
      (42 ^ 11), eventually_gt_atTop (0:ℝ)] with v hl hu hv
  intro y hy hsize
  let R := max (3*y) (42*Real.log v)
  let B := ⌈y / Real.log v⌉₊
  have hlp : 0 < Real.log v := by linarith only [hl]
  have hceil : y ≤ B * Real.log v := (div_le_iff₀ hlp).mp (Nat.le_ceil _)
  have hb : (B:ℝ)*Real.log v ≤ y + Real.log v := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (show 0 ≤ y / Real.log v by positivity)).le hlp.le
    rwa [add_mul,div_mul_cancel₀ _ hlp.ne',one_mul] at h
  have h₁ : 3*y ≤ R := le_max_left _ _
  have h₂ : 42*Real.log v ≤ R := le_max_right _ _
  have hr : 0 ≤ R := by linarith only [h₂,hl]
  have hp : R ^ 11 ≤ v := by
    change (42:ℝ)^11 ≤ rexp (Real.log v) / (Real.log v)^11 at hu
    rw [Real.exp_log hv,le_div_iff₀ (by positivity),← mul_pow] at hu
    unfold R
    rcases max_choice (3*y) (42 * Real.log v) with h | h
    · rw [h]; exact hsize
    · rw [h]; exact hu
  have hh : (((2 * B + 5 : ℕ) : ℝ) * Real.log v) ≤ (5/6)*R := by
    push_cast
    linarith only [h₁,h₂,hb]
  have hg : 2 * (((3 * B + 8 : ℕ) : ℝ) * Real.log v) ≤ 3*R := by
    push_cast
    linarith only [h₁,h₂,hb,hl]
  refine ⟨B,hceil,?_,?_⟩
  · calc
      _ ≤ 3 * R * ((5/6)*R)^10 :=
        mul_le_mul hg (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)
      _ = (3*(5/6)^10) * R^11 := by rw [mul_pow, pow_succ R 10]; ring
      _ ≤ R^11 := mul_le_of_le_one_left (by positivity) (by norm_num)
      _ ≤ _ := hp
  · exact (pow_le_pow_left₀ (by positivity) (hh.trans (by linarith only [hr])) _).trans hp

/-- A single threshold for all multipliers fitting the polynomial window. -/
theorem tail {d q : ℕ} [Fact d.Prime] [NeZero q] (hd : d ≠ 2) (hc : q.Coprime d)
    :
    ∀ᶠ v : ℝ in atTop, ∀ x : ℝ, 1 ≤ x → (3 * Real.log x)^11 ≤ v →
      x * |New.primeRemainder d q (Real.exp v)| ≤ 1 := by
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  have h_transform (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) := by
    simp [F, integral_primeRemainder hd hc hs, LandauRows.ofReal_re_logDerivMean_one hd hc]
  have h_bound := transform_at_fixed_degree (R := fun v => primeRemainder d q (rexp v))
      (by fun_prop [primeRemainder, lambdaKSum])
      (fun u v ↦ abs_primeRemainder_exp_sub_le) h_transform region
  filter_upwards [h_bound, fixed_degree,
    eventually_ge_atTop (1 : ℝ)] with v hv hdeg hv₁
  intro x hx hlog
  obtain ⟨B,hB,h₁,h₂⟩ := hdeg (Real.log x) (Real.log_nonneg hx) hlog
  have hh := hv B h₁ h₂
  have hv_pos := zero_lt_one.trans_le hv₁
  have hpow : x ≤ v ^ B := by
    calc
      x = rexp (Real.log x) := (Real.exp_log (zero_lt_one.trans_le hx)).symm
      _ ≤ rexp ((B : ℝ) * v.log) := Real.exp_le_exp.mpr hB
      _ = v ^ B := by rw [Real.exp_nat_mul, Real.exp_log hv_pos]
  apply (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hx)).trans
  rw [← mul_div_assoc, mul_one]
  exact (div_le_one (by positivity)).mpr hpow


#print axioms region
#print axioms fixed_degree
#print axioms tail
end
end AegisOmega.FixedRegion
