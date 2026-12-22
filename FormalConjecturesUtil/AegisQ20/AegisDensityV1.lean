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
Adapted from Levent Alpöge, GRH, readable edition by Anthropic, PBC.
Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.
See AEGIS1912/upstream/{LICENSE,NOTICE,ATTRIBUTION.md}.
Modified for AEGIS: split the two scales in New/Reduction/Data/Existence.lean
(Parameters.IsLargeScale.exists_isAdmissibleData), keep the new cardinality
estimate, and recompute the admissible prime level for the resulting weights.
-/
public import FormalConjecturesUtil.AegisQ20.AegisPlacesV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Density at a prescribed prime scale. No zero-location input. -/

open New Finset Real Filter NumberField ClassGroup NeZero QuadField
namespace AegisOmega.Discrete.Lift
noncomputable section
set_option maxHeartbeats 4000000
set_option autoImplicit false

private lemma select_dense {P : Parameters} {x n k : ℕ} {W U : ℝ}
    (hsml : P.IsLargeScale k (log x) U) (hUW : U ≤ W)
    (h_scale : P.IsLargeScale n (log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)),
      P.IsAdmissibleData x W m r s b T g α N β ∧ (towerDeg s : ℝ) ≤ #T * U ^ 6 := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- ranks and field; `W ≤ m ≤ 2 ^ s ≤ W ^ n` and `q₂ s ^ 2 ≤ W ^ n`
  obtain ⟨m, r, s, hm, hr, -, hr_upper, ⟨e, hm_pow, hs_eq⟩, -, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  -- Choose the places at U before fixing the weights and the prime level at W.
  have h_small : 1e6 * log x ≤ U := by linarith [hsml.mul_y_le_W]
  obtain ⟨T, h_class_T, h_card, h_sparse⟩ := P.exists_isSparse_of_ranks (by linarith) hsml.n_pos
    hm_lower hr_upper h_pow hs (hUW.trans hW_le) (hsml.two_pow_le hs)
    h_small hsml.pow_le hsml.mul_two_pow_le
  have h_budget := h_card.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hsml.one_le) hUW 6) (Nat.cast_nonneg _))
  -- scales and weights
  obtain ⟨b, hb, hb_eq, hL, -⟩ := h_scale.exists_isLeast_dvd_log_log_mem_Icc hs
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp W⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp W⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  -- primes and level, from windows that start in `[L, 24 m L] ⊆ [W, W ^ (n + 7)]`
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    rw [Parameters.q₂, ← pow_mul] at h_modulus ⊢
    refine h_window _ (by omega) (mod_cast h_modulus) U ⟨by linarith, ?_⟩
    calc U ≤ m * (24 * L) := by linarith
      _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]
  have h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L := by
    grw [h_scale.classNumber_le, ← sq, hL_sq]
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ := P.exists_prime_pair_norm s hW_pos h_classNumber_le
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨N, β, hN, hN_mod, hN_log, hβ⟩ := P.exists_prime_log_mem_Icc_mul_star_eq hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.q₁_mul_d_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  exact ⟨m, r, s, b, T, ![p₀, p₁], α, N, β,
    { isLeast_m := by simpa [exp_half, exp_log hx_pos] using hm
      isLeast_r := by simpa [exp_five_mul_log hx_pos] using hr
      two_pow_eq := h_pow, isLeast_b := hb
      placeClass_eq_neg_one := h_class_T, towerDeg_le := by grw [h_budget, hL.1]
      sparse := h_sparse
      levelPrime_prime i := (hg i).prime, levelPrime_modEq_one i := (hg i).modEq_one
      levelPrime_injective := _root_.injective_pair_iff_ne.2 h_ne
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      α_mul_star := h_norm
      N_prime := hN, N_modEq_one := hN_mod, log_N_mem := hN_log, β_mul_star := hβ }, h_card⟩


/-- The scale of the prime window is fixed by ε. The loss of places may
instead be paid at any smaller positive exponent η at the same integer x. -/
theorem two_scales (P : Parameters) {η ε : ℝ}
    (hη : 0 < η) (hle : η ≤ ε) (hlt : ε < 1/100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.natX = x ∧
      (x : ℝ) ^ (ε/6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x : ℝ)^ε) ((x : ℝ)^ε + 1) ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * (x : ℝ)^η := by
  have hε := hη.trans_le hle
  obtain ⟨n,hw⟩ := P.exists_eventually_isLargeScale hε hlt
  obtain ⟨k,hu⟩ := P.exists_eventually_isLargeScale hη (hle.trans_lt hlt)
  have h4 : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hw' : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε/6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hw, hu, eventually_ge_atTop (1:ℕ),
    hw'.eventually (exists_prime_modEq_one_log_mem _ (n+7) h4),
    eventually_exists_data_of_isAdmissibleData P hε hlt] with x hW hU hx hp ha
  have hle' : (x:ℝ)^(η/6) ≤ (x:ℝ)^(ε/6) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hx) (by linarith)
  obtain ⟨m,r,s,b,T,g,α,N,β,hdata,hcard⟩ := select_dense hU hle' hW hp
  obtain ⟨D,hfields,hy,hL⟩ := ha m r s b T g α N β hdata
  refine ⟨D,hfields.natX_eq,hy,hL,?_⟩
  obtain rfl : D.towerExp = s := hfields.towerExp_eq
  rw [rpow_div_six_pow_six] at hcard
  rw [D.card_aPlaces, eq_of_heq hfields.bPlaces_heq]
  exact hcard

#print axioms two_scales
end
end AegisOmega.Discrete.Lift
