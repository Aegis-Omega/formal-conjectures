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

public import FormalConjecturesUtil.AegisQ20.AegisSquareDataV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/UpperBound/Divisibility/{JetExponent,MarkedPrimes}.lean.
Use only one log in the jet loss. In the collision estimate 2 suffices,
in the local prediction 5 suffices and the transfer needs one log.
-/

noncomputable section
namespace New.Data
open Finset Real Nat
variable {P : Parameters} {D : Data P} {p : ℕ} [q : Fact p.Prime] {j : ℕ}

lemma thin_collision (hp : D.IsSmallNonsplit p)
    (h_not_exceptional : ¬D.IsExceptional p) :
    D.m * D.collisionSum p ∅ ≤ D.thinLoss p := by
  grw [thinLoss, ← (D.le_of_hasLogBound : 2 ≤ (Real.sqrt D.logB))]
  split
  · -- If `p ≡ ±1` modulo `m`, the loss has the factor `m`, and it is enough that exponents are
    -- positive.
    grw [collisionSum_le (o := 1) (by grind [IsCollision, mem_positivePartnerExponents])]
    grind
  · -- Otherwise a collision has `e` an odd multiple of `o₀`. So either there is none, or `o₀` is
    -- odd and exceeds `ceilLogLifts p`, as `p` is not exceptional; and `m ≤ p ^ ceilLogLifts p`.
    have h_far {τ : D.Φ} {e : ℕ} (hc : D.IsCollision p ∅ τ e) : D.ceilLogLifts p + 1 ≤ e := by
      obtain ⟨h_ne, h_odd, h_dvd⟩ := hc.ne_and_odd_and_dvd
      grind [IsExceptional, chiK_cases, Odd.of_dvd_nat, Nat.le_of_dvd h_odd.pos h_dvd]
    grw [collisionSum_le h_far, le_pow_clog q.1.one_lt D.m, ← ceilLogLifts]
    have hp_ne : p ≠ 0 := q.1.ne_zero
    simp [pow_succ, field]

lemma thin_divisibilityBound (hj : j < D.m) (hp : D.IsSmallNonsplit p) (S : Finset D.Φ) :
    D.gain p / D.m - D.collisionSum p S +
        piPrimeValuation P.d p * #(D.aPlaces ∩ S) * (D.a / D.x₁) -
        D.f * (Real.sqrt D.logB) * (D.a / p) / D.m ≤
      D.divisibilityBound p j S := by
  classical
  -- Put `u = a / (p m)`. Apart from collisions the losses at one place add up to at most `5 u`.
  -- The sizes of the rank and of `p`, as instances for `D.le_of_hasLogBound`.
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have hp_size : D.HasLogUpper p D.logX₁ := D.hasLogUpper_of_le_of_nonneg hp.1.le p.cast_nonneg
  set u : ℝ := D.a / p / D.m with hu
  set γ : ℝ := gammaPrime P.d p
  set v : ℝ := piPrimeValuation P.d p
  have hv_pos : 0 < v := piPrimeValuation_pos P.d p
  have hv_le : v ≤ 1 := piPrimeValuation_le_one P.d p
  have h_err : v * (clog p ⌈D.x₁⌉₊ * (2 * D.x ^ 60)) ≤ u := by
    grw [hv_le, one_mul, clog_le_of_le_pow (Nat.lt_pow_self q.out.one_lt).le,
      Nat.ceil_lt_add_one (HasLogBound.pos D).le]
    exact D.le_of_hasLogBound
  have h_place (τ : D.Φ) :
      (if τ ∈ D.aPlaces then D.localPrimeSum p D.a τ else 0) +
          D.k * D.localPrimeSum p (D.weight τ) τ +
          v * (if τ ∈ D.aPlaces ∩ S then D.a / D.x₁ else 0) ≤
        v * ∑' e, partnerTerm p j S τ e + γ * (if τ ∈ D.aPlaces ∩ S then (D.a : ℝ) else 0) +
          (∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) + 2 * u := by
    -- A collision costs at most `v ≤ 1` times its term.
    linarith [localPrimeSum_add_le_mul_tsum_partnerTerm_add hj hp S τ,
      gammaPrime_mul_lowColumns_le (p := p) hj τ,
      mul_le_of_le_one_left (tsum_nonneg fun e ↦ by positivity :
        0 ≤ ∑' e : ℕ, if D.IsCollision p S τ e then (D.a / p ^ e : ℝ) else 0) hv_le]
  have h_sum : ∑ τ ∈ D.aPlaces, D.localPrimeSum p D.a τ + D.k * D.localPrimeSumTotal p +
        v * #(D.aPlaces ∩ S) * (D.a / D.x₁) ≤
      v * ∑ τ, ∑' e, partnerTerm p j S τ e + γ * (#(D.aPlaces ∩ S) * D.a) + D.collisionSum p S +
        D.f * (2 * u) := by
    simpa [sum_add_distrib, ← mul_sum, localPrimeSumTotal, collisionSum, mul_assoc, mul_left_comm,
      f,
      Core.numInfPlaces, -mem_inter] using
      sum_le_sum (s := univ) fun τ _ ↦ h_place τ
  have h_count : D.n (j + 1) ^ 3 * (1 + logb p (max (boxes D.columnCount (D.n (j + 1))) 1 : ℕ)) ≤
    u := by
    grw [one_add_logb_boxes_le hj]
    exact D.le_of_hasLogBound
  have h_losses : D.f * (5 * u) ≤ D.f * (Real.sqrt D.logB) * (D.a / p) / D.m := by
    grw [mul_div_assoc, mul_assoc, ← hu, (D.le_of_hasLogBound : 5 ≤ (Real.sqrt D.logB))]
  rw [divisibilityBound, boxes_sub_boxes_eraseHeightOne hj, gain,
    mul_div_cancel_left₀ _ (HasLogBound.pos D).ne', mul_assoc (D.f : ℝ) (_ ^ 3)]
  have h_predicted : v * ∑ τ, ∑' e, partnerTerm p j S τ e - D.f * (2 * u) ≤
      predictedDivisibility P.d p (P.partner D.towerExp p) (eraseHeightOne D.columnCount S)
        (D.n (j + 1)) :=
    sub_le_predictedDivisibility (p := p) hj S
  linarith [mul_le_mul_of_nonneg_left h_count (D.f.cast_nonneg (α := ℝ))]

lemma IsMarked.transfer_thin (hj : j < D.m) [PadicPlace p]
    {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) :
    #Λ * D.transferExponent p + D.ceilLogLifts p * ∑ σ ∈ placesInducing Λ, D.lowColumns j σ ≤
      D.thinLoss p / D.m + #(D.aPlaces ∩ placesInducing Λ) * (D.a / D.x₁) := by
  -- The size of `p < x₁`, as an instance for `D.le_of_hasLogBound`.
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hp : 0 < p := q.1.pos
  have h_place (σ : D.Φ) (hσ : σ ∈ placesInducing Λ) :
      D.ceilLogLifts p * (D.lowColumns j σ : ℝ) ≤ D.a / p / D.m + ite (σ ∈ D.aPlaces) (D.a / D.x₁)
        0 := by
    obtain ⟨h_inert, -, h_odd, h_order⟩ := hΛ.isExceptional
    -- A place inducing a prime of `Λ` is not a b-place, so it has about `a / x₁` low columns.
    grw [lowColumns_le hj σ, hΛ.cast_weight_eq σ (.inl (by simpa using hσ))]
    obtain hpm | hmp := le_total p D.m
    · grw [hpm]
      split <;> simpa using D.le_of_hasLogBound
    · -- Here `ceilLogLifts p = 1`, so the odd number `o₀ p ≤ ceilLogLifts p` is `1`: the orbit of
      -- the a-place that induces `inducedPlace σ` under `-p` consists of a-places, and `σ` lies on
      -- it.
      have h_one : D.ceilLogLifts p = 1 := clog_eq_one D.nat_le_of_hasLogBound hmp
      have h_aPlace : σ ∈ D.aPlaces := by
        grind [inducedPlace_eq_or_star_iff, hΛ.induced_by_aPlace, aPlaces, one_pow, o₀,
          orderOf_eq_one_iff]
      grw [h_one, ite_eq_left h_aPlace, add_comm]
      simpa using D.le_of_hasLogBound
  grw [cast_sum, mul_sum, sum_le_sum h_place, ← thin_base, hΛ.card_le, transferExponent]
  -- What remains once the sums over the a-places cancel holds by orders of magnitude.
  suffices (D.f ^ 2 * D.ceilLogLifts p * (D.n D.m + D.ceilLogLifts p) * p +
      #(placesInducing Λ) * D.a / D.m : ℝ) ≤ D.f * D.a * (Real.sqrt D.logB) / D.m by
    simpa [inter_comm, ← add_assoc, sum_add_distrib, field]
  exact D.le_of_hasLogBound

#print axioms thin_collision
#print axioms thin_divisibilityBound
#print axioms IsMarked.transfer_thin
end New.Data
end
