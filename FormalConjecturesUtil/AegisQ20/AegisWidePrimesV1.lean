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

public import FormalConjecturesUtil.AegisQ20.AegisPlacesV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Prime windows with a growing exponent

Adapted from Levent Alpöge's proof, Anthropic readable edition,
`Lib/Analytic/Primes.lean`, proofs of
`New.eventually_norm_logDeriv_entireL_le_near_one` and
`New.exists_prime_modEq_one_log_mem`.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0.

Changes: keep the zero-free parameter l independent of the radius parameter X,
then take l = 3w² and X = exp(w/2). The threshold is independent of n ≤ 2w.
-/

namespace AegisOmega.Discrete.Lift

open New ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory LSeries Finset Real
  Topology vonMangoldt Chebyshev Polynomial ZMod MulChar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Once l is large enough for the fixed real characters, any X ≥ 2l²⁵
works simultaneously for all levels M^k ≤ exp l. -/
lemma wide_logDeriv (M : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ l : ℝ in atTop, ∀ X : ℝ, 2 * l ^ 25 ≤ X →
      ∀ k : ℕ, 1 < k → ∀ (χ : DirichletCharacter ℂ (M ^ k)) (s : ℂ),
      (M : ℝ) ^ k ≤ rexp l → ‖s - 1‖ ≤ X⁻¹ →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ X := by
  have h_inv : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop (10 ^ 10),
    h_inv.eventually (eventually_all.2 fun χ₀ : DirichletCharacter ℂ (M ^ 2) ↦
      eventually_le_norm_regularL χ₀)] with l hl h_near X h_pow k hk χ s hq hs
  have hl_pow : 1 ≤ l ^ 25 := one_le_pow₀ (by linarith)
  have h_re_lower : 1 - 1 / l ^ 25 ≤ s.re := by
    have h_inv_le : X⁻¹ ≤ 1 / l ^ 25 := by
      simpa using inv_anti₀ (by linarith : 0 < l ^ 25) (show l ^ 25 ≤ X by linarith)
    have h_re : |s.re - 1| ≤ X⁻¹ := by simpa using (abs_re_le_norm (s - 1)).trans hs
    linarith [abs_le.1 h_re]
  have h_norm : ‖s‖ ≤ rexp l := by
    linarith [norm_le_norm_sub_add s 1, norm_one (α := ℂ), Real.add_one_le_exp l,
      inv_le_one_of_one_le₀ (show 1 ≤ X by linarith)]
  have h_level : ((M ^ k : ℕ) : ℝ) ≤ rexp l := by simpa using hq
  have h_not_small : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖ := fun hχ ↦ by
    obtain ⟨χ₀, h_eq⟩ := exists_regularL_eq_of_sq_eq_one hM hk hχ
    simpa only [h_eq] using h_near χ₀
  exact (norm_logDeriv_entireL_le χ hl h_level h_not_small h_re_lower h_norm).imp_right
    fun h_le ↦ h_le.trans h_pow

/-- A logarithmic window of width exp w suffices even when n grows up to 2w.
Both the level and the left endpoint may reach exp((n + 7)w). -/
theorem wide_primes (M : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ w : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ 2 * w → ∀ k : ℕ, 1 < k →
      (M : ℝ) ^ k ≤ (Real.exp w) ^ (n + 7) →
      ∀ U ∈ Set.Icc (Real.exp w) ((Real.exp w) ^ (n + 7)),
        ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧
          Real.log p ∈ Set.Icc U (U + Real.exp w) := by
  let b (j : ℕ) : ℂ := ↑(if j.Prime then 0 else vonMangoldt j : ℝ)
  obtain ⟨C, hC⟩ : Summable fun j ↦ ‖term b (1 + -4⁻¹) j‖ := summable_vonMangoldt_not_prime
  have hL : Tendsto (fun w : ℝ ↦ 3 * w ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (by positivity)
  filter_upwards [hL.eventually (wide_logDeriv M hM),
    (tendsto_exp_mul_div_rpow_atTop ((50 : ℕ) : ℝ) 2⁻¹ (by simp)).eventually_gt_atTop
      (2 * 3 ^ 25),
    eventually_ge_atTop 400, eventually_ge_atTop (2 * C)] with
    w h_free h_growth hw hwC n hn k hk hq U ⟨hWU, hU⟩
  let X := rexp (w / 2)
  let l := 3 * w ^ 2
  have hw0 : 0 < w := by linarith
  have hX : 0 < X := Real.exp_pos _
  have hX200 : 200 ≤ X := by unfold X; linarith [Real.add_one_le_exp (w / 2)]
  have hXC : C ≤ X := by unfold X; linarith [Real.add_one_le_exp (w / 2)]
  have hXsq : X ^ 2 = rexp w := by unfold X; rw [pow_two, ← Real.exp_add, add_halves]
  have hl : 10 ≤ l := by unfold l; nlinarith only [hw]
  have h_pow : 2 * l ^ 25 ≤ X := by
    simp only [rpow_natCast] at h_growth
    calc
      2 * l ^ 25 = (2 * 3 ^ 25) * w ^ 50 := by unfold l; ring
      _ ≤ rexp (2⁻¹ * w) := ((lt_div_iff₀ (by positivity)).1 h_growth).le
      _ = X := by unfold X; rw [show 2⁻¹ * w = w / 2 by ring]
  -- The same polynomial bound also gives enough room in the circle comparison.
  have h_exp : 3 * rexp (2 * l + 2) < rexp (4⁻¹ * X) := by
    have hsq : 10 * l ≤ l ^ 2 := by nlinarith only [hl]
    have hp : l ^ 2 ≤ l ^ 25 :=
      pow_le_pow_right₀ (by linarith : 1 ≤ l) (by decide : (2 : ℕ) ≤ 25)
    calc
      _ ≤ rexp 3 * rexp (2 * l + 2) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
      _ < _ := by rw [← Real.exp_add, Real.exp_lt_exp]; linarith only [hl, hsq, hp, h_pow]
  have h_top : rexp w ^ (n + 7) ≤ rexp l := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    unfold l
    push_cast
    nlinarith only [hw, hn, hw0]
  have hU_pos : 0 < U := (Real.exp_pos w).trans_le hWU
  have h_low : X ^ 2 ≤ U := hXsq.trans_le hWU
  have h_upper : U ≤ rexp l := hU.trans h_top
  set q : ℕ := M ^ k
  have hq_cast : (q : ℝ) ≤ rexp l := by simpa [q] using hq.trans h_top
  rw [← hXsq]
  simp only [← natCast_eq_natCast_iff, Nat.cast_one, Set.mem_Icc]
  let a (j : ℕ) : ℂ := residueClass (1 : ZMod q) j
  let F (z : ℂ) : ℂ :=
    (1 - z * ∑ χ : DirichletCharacter ℂ q, logDeriv (entireL χ) (1 + z)) / q.totient
  have h_series (z : ℂ) (hz : 0 < z.re) : LSeriesHasSum a (1 + z) (F z / z) :=
    hasSum_residueClass_one q hz
  have h_disc {z : ℂ} (hz : ‖z‖ ≤ X⁻¹) (χ : DirichletCharacter ℂ q) :
      entireL χ (1 + z) ≠ 0 ∧ ‖logDeriv (entireL χ) (1 + z)‖ ≤ X :=
    h_free X h_pow k hk χ (1 + z) (hq.trans h_top) (by simpa)
  have hF (z : ℂ) (hz : ‖z‖ ≤ X⁻¹) : ‖F z‖ ≤ 2 := norm_one_sub_mul_sum_div_totient_le fun χ ↦ by
    grw [norm_mul, hz, (h_disc hz χ).2, inv_mul_cancel₀ hX.ne']
  by_contra h_none
  let P (z : ℂ) : ℂ := ∑ j ∈ .range ⌈U.exp⌉₊, term a (1 + z) j
  let G (z : ℂ) : ℂ := (F z - z * P z) / (2 - U * z - 4⁻¹ * X * (1 + X * z) ^ 2).exp
  suffices h_circle : ∀ z : ℂ, ‖z‖ = X⁻¹ → ‖G z‖ ≤ 3 * U by
    have hG : AnalyticOnNhd ℂ G (Metric.closedBall 0 X⁻¹) := fun s hs ↦
      (analyticOnNhd_sub_mul_sum_term q ⌈U.exp⌉₊ (fun z hz χ ↦ (h_disc hz χ).1) s hs).div
        (by fun_prop) (Complex.exp_ne_zero _)
    have h_zero : ‖G 0‖ ≤ 3 * U := by
      simpa using norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 (inv_pos.2 hX)
        (hG.differentiableOn.diffContOnCl_ball le_rfl) (by simpa using h_circle)
    have h_value : ‖G 0‖ = rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      simp [G, F, norm_exp, Real.exp_sub, field]
    have h_large : 3 * U < rexp (4⁻¹ * X) / rexp 2 / q.totient := by
      rw [lt_div_iff₀ (mod_cast Nat.totient_pos.2 (NeZero.pos q)), lt_div_iff₀ (exp_pos 2)]
      calc
        3 * U * q.totient * rexp 2 ≤ 3 * rexp l * rexp l * rexp 2 := by
          grw [Nat.totient_le, hq_cast, h_upper]
        _ = 3 * rexp (2 * l + 2) := by rw [two_mul, Real.exp_add, Real.exp_add]; ring
        _ < rexp (4⁻¹ * X) := h_exp
    linarith
  intro z hz
  rw [norm_div, norm_exp, div_le_iff₀' (by bound)]
  refine norm_sub_mul_sum_term_le (residueClass_nonneg _) h_series hF hC hXC hX200 h_low
    (fun j hj ↦ ?_) hz
  by_cases h_prime : j.Prime
  · have h_class : (j : ZMod q) ≠ 1 := fun h ↦ h_none ⟨j, h_prime, h, hj⟩
    simp [residueClass, h_class]
  · simpa [b, h_prime, abs_of_nonneg, residueClass_nonneg] using residueClass_le (1 : ZMod q) j

#print axioms wide_logDeriv
#print axioms wide_primes

end
end AegisOmega.Discrete.Lift
