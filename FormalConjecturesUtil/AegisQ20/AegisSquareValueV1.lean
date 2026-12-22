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

public import FormalConjecturesUtil.AegisQ20.AegisSquareAlgebraicV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/OneLift/HeckeValues/TwistedRatio.lean (heightLe_of_eq_zpow_mul)
and TwistedValueHeights.lean (heightLe_inv_ratio and heightLe_inv_heckeValueProd_div).
Copyright 2026 Anthropic, PBC.

We use the smaller denominator sum from SquareFamily in the projection
estimate. We bound the test multiplier and the ramified ratios at the
same scale f a (log b)^(7/6) / (m k) before summing over the main pairs.
-/

noncomputable section
namespace New.Data
open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar
variable {P : Parameters} {D : Data P}

/-- Powers of the modulus have local norm one by coprimality. -/
lemma SquareFamily.heightLe_of_eq_zpow_mul {c c' : ℝ} {y y' : PrimePadicIso → ℂ}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.SquareFamily θ) (h_height : HeightLe c y)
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
theorem heightLe_inv_ratio_square {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.SquareFamily θ)
    (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (6 * D.squareBudget - D.directionAmount) fun ι : PrimePadicIso ↦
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
  have h_budget : D.f * D.m / D.k * D.b + 3 * D.x ^ 34 ≤ D.squareBudget := D.le_of_hasLogBound
  have hc₀_le (σ : ℂ ≃+* ℂ) : ‖σ c₀‖ ≤ exp D.squareBudget :=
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
  have h_proj : HeightLe D.squareBudget fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) := by
    refine .of_le hγ.sum_le fun ι ↦ ?_
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
    simpa only [h_line] using (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι)
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  have h_pair : HeightLe (2 * D.squareBudget + ∑ τ, D.primeSum (D.weight τ) τ) fun ι ↦
      ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := D.squareBudget + D.squareBudget)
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
  refine ((((heightLe_norm_trivialLift_sq_square hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [directionAmount, sum_sub_distrib, Nat.cast_ofNat]
    linarith [(D.le_of_hasLogBound : D.x₁ ≤ D.squareBudget)]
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
theorem heightLe_inv_heckeValueProd_div_square {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.SquareFamily θ) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x₁ + D.k * (6 * D.squareBudget - D.directionAmount))
      fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  -- A main pair costs `6 squareBudget - directionAmount`, and a ramified pair costs `x₁`.
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main : HeightLe (∑ _a ∈ A, (6 * D.squareBudget - D.directionAmount))
      (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹) :=
    HeightLe.prod fun a ha ↦ heightLe_inv_ratio_square hθ j _ (h_main a ha)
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

#print axioms SquareFamily.heightLe_of_eq_zpow_mul
#print axioms heightLe_inv_ratio_square
#print axioms heightLe_inv_heckeValueProd_div_square
end New.Data
end
