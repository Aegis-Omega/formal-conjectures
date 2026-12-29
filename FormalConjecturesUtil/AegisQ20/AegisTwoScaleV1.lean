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
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
Adapted from Levent Alpöge's proof, Anthropic readable edition,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Data/Existence.lean (prime scales, fields and assembly)
and grh/src/New/Reduction/PrimeSums.lean (cardinality of the class of 1).
From AegisSplitAssemblyV1 at 8db0e426. Further change: choose the secondary cutoff independently.
Previous changes for AEGIS: separate the dimension of the prime windows from the
sparse-place construction and keep the cardinality bound before rounding.
-/
public import FormalConjecturesUtil.AegisQ20.AegisSplitAssemblyV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Two separate sizes for the secondary cutoff and the principal level

The prime windows and sparse places still use W. Only the integer divisor
of b and the weights use V, which may be much smaller than W.
-/

namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

theorem Parameters.PrimeScale.secondary_multiple {P : Parameters} {s n : ℕ} {y V W : ℝ}
    (hsw : P.PrimeScale n y W) (hs : s ≤ 32 * y) (hv : 1 ≤ V) (hvw : V ≤ W) :
    ∃ b : ℕ, IsLeast {b : ℕ | P.q₁ s * ⌊exp V⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      exp (log b) = b ∧ log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      log (log b) ∈ Set.Icc (6 * log W) (6 * log W + 1) := by
  have hq : P.q₁ s ≤ W ^ n := by
    grw [Nat.le_mul_of_pos_right (P.q₁ s) P.d_prime.pos, hsw.q₁_mul_d_le hs]
  have hw : 0 ≤ W := zero_le_one.trans hsw.one_le
  have ht : (P.q₁ s * ⌊exp V⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    grw [← pow_mul_exp_le_exp_pow_six hsw.one_le hsw.add_one_le, Nat.cast_mul,
      hq, Nat.floor_le (exp_pos V).le, hvw]
  obtain ⟨b, hb, h_lower, h_upper⟩ := exists_isLeast_dvd_and_exp_lt
    (mul_pos (NeZero.pos _) (Nat.floor_pos.2 (one_le_exp (zero_le_one.trans hv)))) ht
  have hW_pow : 1 ≤ W ^ 6 := one_le_pow₀ hsw.one_le
  have h_log_pow : log (W ^ 6) = 6 * log W := by simp
  refine ⟨b, hb, exp_log ((exp_pos _).trans hb.1.2), ⟨h_lower, h_upper⟩,
    h_log_pow.ge.trans (log_le_log (by linarith) h_lower), ?_⟩
  rw [← h_log_pow, log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
  nlinarith [add_one_le_exp 1]

/-- All witnesses use the same weights, sparse set and level. -/
theorem Parameters.PrimeScale.exists_two_scale_fields {P : Parameters} {x n : ℕ} {V W : ℝ}
    (h_scale : P.PrimeScale n (log x) W) (h_sparse : P.SparseScale (log x) W)
    (hV : 2e6 * log x ≤ V) (hVW : V ≤ W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ D : Data P, D.natX = x ∧ D.logX = log x ∧
      D.natX₁ = ⌊exp V⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W ^ 6) < b} D.natB ∧
      IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} D.m ∧
      IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} D.r ∧
      D.logX₁ ∈ Set.Icc (V - 1) V ∧ D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * W ^ 6 := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- The same ranks determine the sparse set and the prime level.
  obtain ⟨m, r, s, hm, hr, hm_upper, hr_upper, ⟨e, hm_pow, hs_eq⟩, hr_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  obtain ⟨T, h_class_T, h_card, h_sparse_T⟩ :=
    h_sparse m r s hm_lower hm_upper hr_upper h_pow hs
  -- scales and weights
  have hV_one : 1 ≤ V := by linarith
  obtain ⟨b, hb, hb_eq, hL, hlow, hupp⟩ := h_scale.secondary_multiple hs hV_one hVW
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp V⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp V⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp V⌋₊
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
  obtain ⟨hx₁_lower, hx₁_upper⟩ := log_floor_exp_mem_Icc (zero_le_one.trans hV_one)
  have h_log_log : log (log ⌊exp V⌋₊) ≤ log W :=
    log_le_log (by linarith only [hV, hx₁_lower, hy]) (hx₁_upper.trans hVW)
  have hr_lower : exp (5 * log x) ≤ r := hr.1.2
  have hcard : (towerDeg s : ℝ) ≤ #T * L :=
    h_card.trans (mul_le_mul_of_nonneg_left hL.1 (by positivity))
  let D : Data P :=
    { m, r, towerExp := s, levelPrime := ![p₀, p₁], N
      natX := x, natX₁ := ⌊exp V⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp V⌋₊, logB := L
      bPlaces := T, piMBar := α, piN := β
      levelPrime_prime i := (hg i).prime
      levelPrime_modEq_one_q₂_sq i := (hg i).modEq_one
      levelPrime_injective := _root_.injective_pair_iff_ne.2 h_ne
      N_modEq_one_q₂_sq := hN_mod, N_prime := hN, log_N_mem := hN_log
      weight := κ
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (zero_le_one.trans hV_one)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith only [hV, hy, hx₁_lower]
      logX₁_le_logB := by linarith only [hx₁_upper,hVW,hL_large,hW_one]
      log_logX₁_le_log_logB := by linarith only [h_log_log,hlow]
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr_lower, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb.1.1, weight_eq _ := rfl
      placeClass_of_mem_bPlaces := h_class_T
      towerDeg_le_card_bPlaces_mul := hcard
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      sparse := h_sparse_T, piMBar_mul_star := h_norm, piN_mul_star := hβ }
  have ha : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  have hm' : IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} m := by
    simpa [exp_half, exp_log hx_pos] using hm
  have hr' : IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} r := by
    simpa [exp_five_mul_log hx_pos] using hr
  refine ⟨D, rfl, rfl, rfl, hb, hm', hr', ⟨hx₁_lower, hx₁_upper⟩, hL, ?_⟩
  rw [ha]
  exact h_card

#print axioms Parameters.PrimeScale.exists_two_scale_fields
end New
