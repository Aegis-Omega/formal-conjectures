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

/- Q20. Uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
Modified by AEGIS on 2026-12-27. See the local attribution notices below. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisSquareDataV1
public import FormalConjecturesUtil.AegisQ20.AegisMarkOperatorV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareHeightV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareChainV1

@[expose] public section

/-! # Use the rescaled operators in the height and volume argument. -/

/- AEGIS Ω, 27 December 2026. The new unit has no auxiliary logarithm. Adapted from AegisSquareDataV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Use the original twists. Keep log f exact on both sides. Adapted from AegisSquareFamilyV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. The height of the untwisted lift. Adapted from AegisSquareAlgebraicV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Keep the actual jet and prime sums. Adapted from AegisSquareValueV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. The same dyadic lift rate now multiplies a smaller scale. Adapted from AegisSquareHeightV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. The original completion estimate is retained. Adapted from AegisSquareChainV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
noncomputable section
namespace New.Data
open Real Finset
variable {P : Parameters} (D : Data P)

abbrev bandUnit : ℝ := D.f * D.a * (D.logB * (Real.exp 1000))
abbrev bandBudget : ℝ := D.bandUnit / (D.m * D.k)

structure BandDenom (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where
  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.bandBudget
  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

structure BandFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where
  exists_denominator_bound (j : D.LiftIndex) : ∃ γ : ℕ → ℝ, D.BandDenom θ j γ

end New.Data
end
end

section
open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

/-- The total clearing cost and the class number term fit the square budget. -/
lemma New.Selmer.sum_clearingBound_band {P : Parameters} (D : Data P) (T : Finset ℕ)
    (hT : ∀ l ∈ T, l.Prime) :
    ∑ l ∈ T, (clearingBound D l * log l +
      padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log l) ≤
        D.bandBudget := by
  calc _ = ∑ l ∈ T, (localDefectBound D l : ℝ) * log l +
        (1 + 2 * D.t) * ∑ l ∈ T, (twistError l D : ℝ) * log l +
        ∑ l ∈ T, (denominatorError D l).toReal * log l +
        ∑ l ∈ T, (padicValNat l D.chosenGroupOrder : ℝ) * log l +
        ∑ l ∈ T, (padicValNat l (Nat.card (StdClasses (n := Unit) D.chosenLevel)) : ℝ) * log l := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast [clearingBound, ENNReal.coe_toNNReal_eq_toReal]
        ring
    _ ≤ 4 * 10 ^ 6 * exp 180 * (D.f * ((D.m : ℝ) / D.k) * D.b * D.logB) +
        (1 + 2 * D.t) * D.x ^ 999 + D.x ^ 4000 + log D.chosenGroupOrder + D.x ^ 30 := by
        grw [sum_localDefectBound_mul_log_le D T hT,
          (isNegligible_twistError D).sum_mul_log_le T hT,
          (isNegligible_denominatorError D).sum_mul_log_le T hT,
          sum_padicValNat_mul_log_le T hT (a := D.chosenGroupOrder) le_rfl,
          (isNegligible_padicValNat_card_stdClasses D).sum_mul_log_le T hT]
    _ ≤ D.bandBudget := by
      have hf : (0 : ℝ) < D.f := by positivity
      have hf0 : 0 ≤ Real.log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
      let logf (u : Bool) : D.HasLogBound u D.f (Real.log (D.f : ℝ)) := by
        constructor
        cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
      exact D.le_of_hasLogBound (by
        clear_aux_decl
        clear * - D hf0
        grind (splits := 99) [D.scale_inequalities])

/-- One choice of twists works simultaneously for every lift index. -/
lemma New.exists_band_family {P : Parameters} (D : Data P) :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.BandFamily θ := by
  have h_twist (κ : PrimePadicIso) : ∃ τ : D.MFoldTwist, Nat.Coprime κ.1 τ.normQ ∧
      (∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ‖κ.2 (p.ratio (τ.powTwist j) s)⁻¹‖ ≤ exp (twistError κ.1 D * log (κ.1 : ℕ))) ∧
      ∀ j : D.LiftIndex, D.HasDenominatorsLe κ.2 (τ.powTwist j) j
        (clearingBound D κ.1 * log (κ.1 : ℕ) +
          padicValNat κ.1 (Nat.card (StdClasses (n := Unit) D.chosenLevel)) * log (κ.1 : ℕ)) :=
    have : ThePrime κ.1 := ⟨⟩
    exists_mFoldTwist_hasDenominatorsLe D ⟨κ.2⟩
  choose θ h_coprime h_ratio h_denominators using h_twist
  -- it remains to sum the bounds over the primes
  have h_error (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) : ∑ l ∈ T, twistError l D * log l ≤ D.x₁ :=
    ((isNegligible_twistError D).sum_mul_log_le T hT).trans D.le_of_hasLogBound
  exact ⟨θ,
    { coprime := h_coprime
      height_le j p s hp := HeightLe.of_le h_error fun κ ↦ h_ratio κ j p s hp
      exists_denominator_bound j := ⟨_, sum_clearingBound_band D, fun κ ↦
        h_denominators κ j⟩ }⟩
end

section
noncomputable section
namespace New.Data
open Fintype Real WeilData CriticalPair AutChar
variable {P : Parameters} {D : Data P}

/-- The untwisted squared norm costs one square budget minus the jet sizes. -/
lemma heightLe_norm_trivialLift_sq_band {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (D.bandBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) fun _ : PrimePadicIso ↦
      ‖trivialLift hp.hasLiftRank TameChar.one‖ ^ 2 := by
  -- Compare with the critical pair with an empty row `q = (υ ^ (-z), z)` of the same rank. The
  -- multiplier is `q.integralAlgebraicPart / ‖φ‖²`: its product with `‖φ‖²` is
  -- `q.integralAlgebraicPart`, integral at every prime, and in its conjugates the unknown constant
  -- of `exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize` cancels.
  obtain ⟨h_card : card (RankOneIndex p.z) = 2 * p.z, hz_two : 2 ≤ p.z⟩ := hp.hasLiftRank
  have h_card_le : card (RankOneIndex p.z) ≤ D.t := by
    have hz_le : p.z ≤ D.r := hp.z_mem.2
    rw [h_card, Data.t]
    lia
  obtain ⟨q, -, h_flat : q.HasEmptyRow (RankOneIndex p.z)⟩ :=
    D.exists_hasEmptyRow (RankOneIndex p.z) (by lia) h_card_le ⟨p.z, h_card⟩ 1
  let normSqP : ℂ := ‖trivialLift hp.hasLiftRank .one‖ ^ 2
  let normSqQ : ℂ := ‖trivialLift h_flat.2 .one‖ ^ 2
  let mult : ℂ := q.integralAlgebraicPart h_flat.2 .one / normSqP
  have h_conj (σ : Gal(ℂ/P.K)) : log ‖σ mult‖ ≤ D.bandBudget - ∑ τ,
    D.jetSize (D.weight τ) := by
    obtain ⟨c, hc⟩ := exists_log_norm_map_norm_sq_trivialLift_eq_add_sum_jetSize D
      (RankOneIndex p.z) σ
    obtain ⟨r₀, -, hr₀_le : q.HasEmptyRow (RankOneIndex p.z) → r₀ ≤ 4 * D.f,
      h_log_q : log ‖σ normSqQ‖ = c + r₀ + ∑ τ, D.jetSize (q.negWeight τ - q.z)⟩ := hc q h_flat.2
    obtain ⟨r, hr_ge : -(4 * D.f) ≤ r, -,
      h_log_p : log ‖σ normSqP‖ = c + r + ∑ τ, D.jetSize (p.negWeight τ - p.z)⟩ :=
        hc p hp.hasLiftRank
    have h_size_q : ∑ τ, D.jetSize (q.negWeight τ - q.z) = 0 := by simp [h_flat, jetSize]
    have h_weight (τ : D.Φ) : D.weight τ ≤ p.negWeight τ - p.z :=
      mod_cast (hp.negWeight_sub_z_mem_Icc τ).1
    have h_size_p : ∑ τ, D.jetSize (D.weight τ) ≤ ∑ τ, D.jetSize (p.negWeight τ - p.z) :=
      Finset.sum_le_sum fun τ _ ↦ by simpa using D.jetSize_le_add (e := 0) (h_weight τ)
    have h_log_mult : log ‖σ mult‖ = log (D.chosenGroupOrder * q.denomBound ^ 2) +
        log ‖σ normSqQ‖ - log ‖σ normSqP‖ := by
      simp [mult, normSqP, normSqQ, CriticalPair.integralAlgebraicPart,
        toAutChar_one_and_toTwist_one_and_Q_one,
        denomBound, log_mul, log_div,
        NeZero.ne]
    have h_log_int : log (D.chosenGroupOrder * q.denomBound ^ 2) ≤ D.x ^ 33 :=
      (log_le_iff_le_exp (by simp [h_flat, denomBound, NeZero.pos])).2
        (chosenGroupOrder_mul_denomBound_sq_le h_flat)
    have h_budget : D.x ^ 33 + 8 * D.f ≤ D.bandBudget := D.le_of_hasLogBound
    linarith [hr₀_le h_flat]
  -- The multiplier takes the whole bound at infinity, and nothing is lost at the primes.
  refine .of_mul_le (H := mult) (α := D.bandBudget - ∑ τ, D.jetSize (D.weight τ)) (e := 0)
    (by simp [mult, normSqP]) (fun σ ↦ ?_) (fun ι ↦ ?_) (by simp)
  · -- `σ` has the same moduli as some `σ'` fixing `K`
    obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
    exact (hσ' mult).trans_le (le_exp_of_log_le (h_conj σ'))
  · -- `integralAlgebraicPart` at the trivial character is integral at every prime
    have h_prod : mult * normSqP = q.integralAlgebraicPart h_flat.2 .one :=
      div_mul_cancel₀ _ (by simp [normSqP])
    change ‖ι.2 (mult * normSqP)‖ ≤ exp 0
    simp [h_prod, norm_integralAlgebraicPart_one_le_one]

end New.Data
end
end

section
noncomputable section
namespace New.Data
open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar
variable {P : Parameters} {D : Data P}

/-- Powers of the modulus have local norm one by coprimality. -/
lemma BandFamily.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.BandFamily θ) (h_height : HeightLe c y)
    (hc : c ≤ c') (hy : ∀ ι : PrimePadicIso, y' ι ≠ 0 → ∃ k : ℤ, y' ι = (θ ι).normQ ^ k * y ι) :
    HeightLe c' y' := by
  choose! k hk using hy
  -- Multiplying by powers of numbers prime to `ℓ` keeps the bound on the height.
  refine (h_height.rpow_mul hc hθ.coprime fun ι ↦ k ι).mono le_rfl fun ι ↦ ?_
  by_cases h_zero : y' ι = 0
  · simp only [h_zero, map_zero, norm_zero, norm_nonneg]
  · rw [hk ι h_zero, Rat.cast_intCast, Real.rpow_intCast, Complex.ofReal_zpow,
      Complex.ofReal_natCast]

/-- The inverse ratio for a main pair retains the full direction term. -/
theorem heightLe_inv_ratio_band {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.BandFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (6 * D.bandBudget - D.directionAmount) fun ι : PrimePadicIso ↦
      (p.ratio ((θ ι).powTwist j))⁻¹ := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp) h_four_le (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.bandBudget := D.le_of_hasLogBound
  have hc₀_le (σ : ℂ ≃+* ℂ) : ‖σ c₀‖ ≤ exp D.bandBudget :=
    (hc₀_small σ).trans (exp_le_exp.2 h_budget)
  let φ (ι : PrimePadicIso) := CriticalPair.trivialLift h_rank ((θ ι).powTwist j)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ' ∧
        ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 ≤
          ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.1 _ ⟨complexToCp ι.2⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.1 _ ⟨(complexToCp ι.2).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.2 (c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1) *
        (‖ι.2 (star c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1)) ≤
        ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.2 (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.2 (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.1.2.pos; positivity) (h_both ι)
  -- The second factor: few congruences.
  obtain ⟨γ, hγ⟩ := hθ.exists_denominator_bound j
  have h_proj : HeightLe D.bandBudget fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) := by
    refine .of_le hγ.sum_le fun ι ↦ ?_
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    simpa only [h_line] using (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι)
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  have h_pair : HeightLe (2 * D.bandBudget + ∑ τ, D.primeSum (D.weight τ) τ) fun ι ↦
      ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := D.bandBudget + D.bandBudget)
      (e := fun l ↦ 2 • (D.localPrimeSumTotal l * log l))
        (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      (fun σ ↦ ?_) (fun ι ↦ ?_) fun T hT ↦ ?_
    · rw [exp_add, map_mul]
      exact norm_mul_le_of_le (hc₀_le σ) (hc₀_le (.trans starRingAut σ))
    · have h_exp : ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 =
          (exp (2 • (D.localPrimeSumTotal ι.1 * log ι.1)))⁻¹ := by
        rw [rpow_def_of_pos (mod_cast ι.1.2.pos), Real.exp_nsmul, ← inv_pow, ← Real.exp_neg,
          mul_neg, mul_comm]
      rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
        div_eq_mul_inv, ← h_exp]
      exact h_both ι
    · linarith [D.sum_localPrimeSumTotal_mul_log_le T hT]
  refine ((((heightLe_norm_trivialLift_sq_band hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [directionAmount, sum_sub_distrib, Nat.cast_ofNat]
    linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.bandBudget)]
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_ne : inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have h_norm : inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) / (‖φ ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (p.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) *
          (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))) := by
    have h_value : (p.ratio ((θ ι).powTwist j))⁻¹ =
        (((θ ι).powTwist j).normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
          ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 / (‖φ ι‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
        div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    have hρι : ρ ι ≠ 0 := hρ ι
    rw [h_value, h_norm]
    generalize inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) = pairings at h_ne
    field_simp
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.2 ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Sum over the main and ramified pairs in the factorisation of the Hecke product. -/
theorem heightLe_inv_heckeValueProd_div_band {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.BandFamily θ) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x₁ + D.k * (6 * D.bandBudget - D.directionAmount))
      fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  -- A main pair costs `6 bandBudget - directionAmount`, and a ramified pair costs `x₁`.
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main : HeightLe (∑ _a ∈ A, (6 * D.bandBudget - D.directionAmount))
      (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹) :=
    HeightLe.prod fun a ha ↦ heightLe_inv_ratio_band hθ j _ (h_main a ha)
  have h_height_ram : HeightLe (∑ _b ∈ B, D.x₁)
      (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹) :=
    HeightLe.prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp [← hA, hB]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp [mul_pow, mul_comm]

end New.Data
end
end

section
namespace New.Data
open Matrix NumberField Function ComplexConjugate IsAlgClosed Module Real Finset DescentPair Rows
open LinearMap Space «GL» LevelPlaces.LevelForm Selmer IsUltrametricDist
open scoped ComplexOrder
variable {P : Parameters} {D : Data P}

lemma band_denominator (D : Data P) :
    3 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) + 10 * D.m * D.x₁ ≤
      (D.liftRate - 8) * (D.k * D.bandBudget) := by
  have hm : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk : (0 : ℝ) < D.k := HasLogBound.pos D
  apply le_of_mul_le_mul_right _ hm
  have he : (D.k : ℝ) * D.bandBudget * D.m = D.bandUnit := by
    rw [bandBudget]
    field_simp
  have he₁ : 10 * D.m * D.x₁ * D.m ≤ D.bandUnit := by
    unfold bandUnit
    exact D.le_of_hasLogBound
  have hL : 0 < D.logB := HasLogBound.pos D
  have hb : 0 < D.b := HasLogBound.pos D
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hx : 0 < D.x := HasLogBound.pos D
  have he₂ : 3 * (D.f * D.m * D.b * (D.logB * (Real.exp 1000))) * D.m =
      (D.liftRate - 9) * D.bandUnit := by
    unfold liftRate bandUnit
    rw [D.cast_a]
    field_simp
    ring
  rw [mul_assoc (D.liftRate - 8), he]
  linarith only [he₁, he₂]

lemma band_lift_height {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.BandFamily θ)
    (j : D.LiftIndex) :
    HeightLe (D.targetDim * (D.k * (D.liftRate * D.bandBudget - D.directionAmount)))
      fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- The ratio is `det (pr U_ξ) / det (pr U_1)` times the `d`-th power of the inverse ratio of
  -- Hecke values.
  obtain ⟨β, hβ_sum, hβ_denom⟩ : ∃ β : ℕ → ℝ, D.BandDenom θ j β :=
    hθ.exists_denominator_bound j
  rw [D.targetDim_eq_finrank_goodForms_spaceW j]
  have hU : IsComparisonOperator j (bandOp j) := band_comparison j
  set d : ℕ := finrank ℂ (D.goodForms (D.spaceW j))
  obtain ⟨C, hC, h_cancel⟩ : ∃ C : ℂ, C ≠ 0 ∧ ∀ ϑ : D.Twist,
      (D.goodLift ϑ j).normDet ^ 2 * (liftCompression (bandOp j) ϑ).det =
        C * (heckeValueProd j ϑ / heckeValueProd j 1) ^ d :=
    hU.exists_normDet_sq_mul_det_eq
  set A : ℝ := D.f * D.m * D.b * (D.logB * (Real.exp 1000))
  let Δ (ϑ : D.Twist) : ℂ := (liftCompression (bandOp j) ϑ).det
  have h_ratio : ∀ ϑ : D.Twist, heckeValueProd j ϑ / heckeValueProd j 1 ≠ 0 := hU.ratio_ne_zero
  have hΔ_ne (ϑ : D.Twist) : Δ ϑ ≠ 0 :=
    right_ne_zero_of_mul ((h_cancel ϑ).trans_ne (mul_ne_zero hC (pow_ne_zero d (h_ratio ϑ))))
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ (Δ 1)‖ ≤ exp (d * (3 * A)) := band_det j σ
  have h_padic (ι : PrimePadicIso) :
      ‖ι.iso (Δ ((θ ι).powTwist j))‖ ≤ exp (d * (D.r * β ι.prime)) :=
    hU.norm_padic_det_liftCompression_le ((θ ι).powTwist j) ι (hθ.coprime ι)
      (hβ_denom ι).clearsProjection
  -- Take `Δ 1` as the denominator; its conjugates and the norms of `Δ ξ` at `ι` bound the height.
  have h_height : HeightLe (d * (3 * A) + d * (D.r * D.bandBudget))
      fun ι : PrimePadicIso ↦ Δ ((θ ι).powTwist j) / Δ 1 := by
    refine .of_mul_le (e := fun l : ℕ ↦ d * (D.r * β l)) (hΔ_ne 1) h_arch (fun ι ↦ ?_)
      fun T hT ↦ ?_
    · simpa only [mul_div_cancel₀ _ (hΔ_ne 1)] using h_padic ι
    · grw [← mul_sum, ← mul_sum, hβ_sum T hT]
  refine (h_height.mul ((heightLe_inv_heckeValueProd_div_band hθ j).pow d)).mono ?_ fun ι ↦ ?_
  · have h_bound : 3 * A + D.r * D.bandBudget +
      (10 * D.m * D.x₁ + D.k * (6 * D.bandBudget - D.directionAmount)) ≤
        D.k * (D.liftRate * D.bandBudget - D.directionAmount) := by
      have hr : (D.r : ℝ) ≤ 2 * D.k := by exact_mod_cast D.r_le_two_mul_k
      have hp : 0 ≤ D.bandBudget := by
        unfold bandBudget bandUnit
        exact (HasLogBound.pos D).le
      unfold A
      linarith only [D.band_denominator,mul_le_mul_of_nonneg_right hr hp]
    rw [← mul_add, ← mul_add]
    gcongr
  · set ρ : ℂ := heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1
    have h_twist : D.liftDeterminant (θ ι) j * Δ ((θ ι).powTwist j) = C * ρ ^ d :=
      h_cancel ((θ ι).powTwist j)
    have h_trivial : D.liftDeterminant 1 j * Δ 1 = C := by
      rw [liftDeterminant, mFoldTwist_one_pow]
      exact (h_cancel 1).trans (by simp [(div_ne_zero_iff.1 (h_ratio 1)).2])
    have hρ : ρ ≠ 0 := h_ratio ((θ ι).powTwist j)
    have h_eq : D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j =
        Δ ((θ ι).powTwist j) / Δ 1 * ρ⁻¹ ^ d := by
      rw [eq_div_of_mul_eq (hΔ_ne _) h_twist, eq_div_of_mul_eq (hΔ_ne _) h_trivial, inv_pow]
      field [hΔ_ne, pow_ne_zero d hρ]
    rw [h_eq, Pi.mul_apply, Pi.pow_apply]

end New.Data
end

section
namespace New.Data
open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap
variable {P : Parameters} {D : Data P}

variable (D) in
theorem band_twists :
    ∃ θ : PrimePadicIso → D.MFoldTwist, D.HasSmallRatios θ ∧ ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.liftRate * D.bandUnit / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j := by
  -- Choose the family that provides the smaller denominators.
  obtain ⟨θ, hθ⟩ := exists_band_family D
  refine ⟨θ, hθ.toHasSmallRatios, fun j hj ↦ ?_⟩
  have hk : (D.k : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
  have h_budget : D.k * (D.liftRate * D.bandBudget) = D.liftRate * D.bandUnit / D.m := by
    rw [bandBudget]
    field_simp
  rw [← h_budget, ← mul_sub]
  exact band_lift_height hθ ⟨j, mem_Icc.1 hj⟩

lemma band_chain {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ)
    (h_single : ∀ j ∈ Icc 1 D.m,
      HeightLe (D.targetDim * (D.liftRate * D.bandUnit / D.m - D.k * D.directionAmount))
        fun ι : PrimePadicIso ↦ D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) :
    HeightLe (D.targetDim * (D.b + D.liftRate * D.bandUnit - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.chainDeterminant (1 : D.MFoldTwist) / D.chainDeterminant (θ ι) := by
  -- Add the heights of the factors of `Z(1) / Z(ξ_ι)`.
  obtain ⟨e, h_factor⟩ := D.exists_chainDeterminant_one_div_eq
  let scalar (ϑ : D.MFoldTwist) : ℝ := (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  -- The power of `Nm Q` costs nothing, and each of the at most `m² t` inverse ratios of Hecke
  -- values costs `x₁`.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ (scalar (θ ι) : ℂ)⁻¹ := by
    have h_cost : D.m * D.m * (D.t * D.x₁) ≤ D.b := D.le_of_hasLogBound
    exact (hθ.heightLe_inv_rpow_mul_prod_quotientRatio e).mono h_cost fun _ ↦ le_rfl
  -- The `m` bounds for the single lifts add up, as `m k D.directionAmount = D.mainAmount`.
  have h_lifts : HeightLe (D.targetDim * (D.liftRate * D.bandUnit - D.mainAmount))
      (∏ j ∈ Icc 1 D.m, fun ι : PrimePadicIso ↦
        D.liftDeterminant 1 j / D.liftDeterminant (θ ι) j) := by
    have hm : (D.m : ℝ) ≠ 0 := (HasLogBound.pos D).ne'
    refine (HeightLe.prod h_single).mono (le_of_eq ?_) fun _ ↦ le_rfl
    rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mainAmount]
    field_simp
  refine ((h_scalar.pow D.targetDim).mul h_lifts).mono (le_of_eq (by ring)) fun ι ↦ le_of_eq ?_
  rw [h_factor, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]

/-! ### The lower bound -/

theorem band_long_exact {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - D.liftRate * D.bandUnit - D.b) ≤
      c + 2 * δ + (D.targetDim - (n : ℝ)) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) := by
  -- Complete `y` to a basis by auxiliary forms `z` and take a twist for each prime.
  obtain ⟨θ, hθ, h_single⟩ := D.band_twists
  obtain ⟨e, γ, hγ_ne, -, hγ_norm, h_span⟩ := D.exists_span_isAuxiliaryForm_eq_top
  obtain ⟨n', z, hz, h_indep, h_card⟩ := exists_extend_basis_of_span_eq_top hy h_span
  have hz_aux (i : Fin n') : D.IsAuxiliaryForm γ (z i) := hz i
  have hz_int (i : Fin n') (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
      (hϑ : Nat.Coprime ι.1 ϑ.normQ) : γ ϑ • D.Θ ϑ (z i) ∈ integralForms ι.place :=
    (hz_aux i).smul_lift_mem_integralForms ι ϑ hϑ
  have hz_short (i : Fin n') (σ : ℂ ≃+* ℂ) :
      D.targetLattice.normSqAt (z i) σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2) :=
    (normSqAt_targetLattice (z i) σ).trans_le ((hz_aux i).normSqAt_lift_le σ)
  -- `|γ| ^ (-2)` is a power of `Nm Q` times `2 m² t` inverse ratios of Hecke values.
  have h_scalar : HeightLe D.b fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ := by
    have h_cost : 2 * (D.m * D.m * (D.t * D.x₁)) ≤ D.b := D.le_of_hasLogBound
    refine ((hθ.heightLe_inv_rpow_mul_prod_turnRatio e).pow 2).mono (mod_cast h_cost)
      fun ι ↦ le_of_eq ?_
    rw [hγ_norm, Pi.pow_apply, inv_pow]
  have h_volume : HeightLe (D.targetDim * (D.b + D.liftRate * D.bandUnit - D.mainAmount))
      fun ι : PrimePadicIso ↦ D.targetLattice.volume 1 / D.targetLattice.volume (θ ι) := by
    simp only [volume_targetLattice]
    exact band_chain hθ h_single
  have h_nonneg : 0 ≤ c + 2 * δ + n' * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) +
      D.targetDim * (D.b + D.liftRate * D.bandUnit - D.mainAmount) :=
    TwistedLattice.covolume_add_index_nonneg injective_lift_targetLattice h_indep h_card hθ.coprime
      hc hδ hγ_ne hz_int hz_short h_scalar h_volume
  have h_dim : (D.targetDim : ℝ) = n + n' := by exact_mod_cast h_card
  rw [show (D.targetDim:ℝ) - n = n' by linarith only [h_dim]]
  linarith only [h_nonneg]

theorem band_long {n : ℕ} {y : Fin n → D.targetForms} {δ c : ℝ}
    (hy : LinearIndependent ℂ y) (hn : (1 - 4 / (D.b * D.x₁ ^ 2)) * D.targetDim ≤ n)
    (hδ : D.targetLattice.IndexLe y δ) (hc : D.targetLattice.CovolumeLe y c) :
    D.targetDim * (D.mainAmount - (D.liftRate + 1/2) * D.bandUnit) ≤ c + 2 * δ := by
  have hsmall : 26 * D.b ≤ D.bandUnit := by
    unfold bandUnit
    exact D.le_of_hasLogBound
  linarith only [band_long_exact hy hδ hc, D.adaptive_completion hn,
    mul_le_mul_of_nonneg_left hsmall D.targetDim.cast_nonneg]

end New.Data
end
