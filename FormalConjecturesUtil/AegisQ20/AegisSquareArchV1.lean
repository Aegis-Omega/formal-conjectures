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

public import FormalConjecturesUtil.AegisQ20.AegisSquareColumnsV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/UpperBound/Size/ArchimedeanSize.lean (row sum, restriction and composite lift).
Copyright 2026 Anthropic, PBC.

Changes: use half of f a (log b)^(7/6) for all excess row lengths. The remaining
half covers the class count, coefficients, kernel constants, restriction
and the 32 f a log b contribution in the original chain estimate.
-/

open Finset Real
namespace New.Data
open Parameters Stirling

/-- The total excess of the row sizes fits into half the square allowance. -/
lemma sum_rowSizeSum_square {P : Parameters} (D : Data P) :
    ∑ j ∈ range D.m, D.rowSizeSum j ≤ D.chainSize + D.squareUnit / 2 := by
  -- Compare each row with its main length; each box of the slack costs at most `25 log b`.
  have h_log : 0 < D.logB := HasLogBound.pos D
  have h_box : log ((2 * D.a : ℕ) + 1) + log (D.M / P.bigOmega D.towerExp) ≤ 25 * D.logB := by
    grw [show ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 from D.le_of_hasLogBound,
      D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
    exact le_of_eq (by ring)
  have h_row (j : ℕ) (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
      D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i)) ≤
        D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i := by
    grw [D.jetSize_le_add (D.diagramWeight_le_rowMainLength_add_rowSlack hj τ i),
      D.rowMainLength_add_rowSlack_le τ i, h_box]
  have h_first : ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) = #D.aPlaces * D.jetSize D.a := by
    simp [columnCount, apply_ite D.jetSize, D.jetSize_zero]
  let main : ℝ :=
    ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) + (D.k - 1) * ∑ τ : D.Φ, D.jetSize (D.weight τ)
  let slack : ℝ := D.f * (25 * D.logB * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) : D.rowSizeSum j ≤ main + slack := by
    calc D.rowSizeSum j
      _ ≤ ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
          (D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i) := by
        grw [rowSizeSum, h_row j (mem_range.mp hj)]
      _ ≤ main + slack := by
        simp only [D.sum_range_jetSize_add_eq]
        grw [D.n_mono (mem_range.mp hj).le]
        simp [main, slack, sum_add_distrib, mul_sum]
  -- A lift has `k - 1` further rows with main length `κ(τ)`; as `s_∞ ≥ 0`, we may count `k`.
  have h_nonneg : 0 ≤ ∑ τ : D.Φ, D.jetSize (D.weight τ) := by
    refine sum_nonneg fun τ _ ↦ ?_
    calc (0 : ℝ) ≤ 20 * D.weight τ * D.logB := by positivity
      _ ≤ D.jetSize (D.weight τ) := (D.jetSize_mem_Icc D.nat_le_of_hasLogBound).1
  -- The error is `O(b log b)` for each of the `m f` pairs `(j, τ)`, and `m b ≤ a`.
  have h_error : D.m * slack ≤ D.squareUnit / 2 := D.le_of_hasLogBound
  calc ∑ j ∈ range D.m, D.rowSizeSum j
      ≤ D.m * (main + slack) := by grw [sum_le_sum h_lift, sum_const, card_range, nsmul_eq_mul]
    _ ≤ D.chainSize + D.squareUnit / 2 := by
        grw [mul_add, h_error]
        simp only [main]
        grw [h_first, sub_le_self (D.k : ℝ) zero_le_one, chainSize]

/-- A weak chain datum suffices for the bound after restriction. -/
lemma weylNormSq_restrictedChain_square {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.squareUnit)) := by
  -- A value of the chain is a sum, over tuples of classes and over `t`, of `Ψ t` times products
  -- of `m` kernels. Bound each product by `R`, count the terms, and restrict to `Y_m`.
  let size (j : ℕ) (ξ : WeylIndex (D.X j) D.columnCount → ℂ) : ℝ := √(weylNormSq (σ ∘ ξ))
  let R : ℝ := (∏ j ∈ range D.m, exp (D.x ^ 50 + D.rowSizeSum j / 2)) * √(exp B)
  let ψ : D.FormX D.m := chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ
  let g : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m (D.borderU y)
  have hg : g D.m = D.borderU y := Pi.mulSingle_eq_same ..
  have h_term (t : D.Translations) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      size D.m (kernelProduct (D.liftKernel (1 : D.Twist).toTameChar) (D.translateDatum t)
        φ.val p D.m) ≤ R :=
    apply_kernelProduct_le_prod_mul _ (fun j _ ↦ size j) (fun _ ↦ exp_nonneg _)
      (fun _ ↦ D.sqrt_weylNormSq_jetMap_le σ t) (fun g ↦ sqrt_le_sqrt (hB g)) p
  have h_coeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ exp (D.x ^ 60) := hΨ.sum_norm_le rfl σ
  have h_count : (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) : ℝ) ≤
      exp (D.x ^ 30) ^ D.m := by
    have h_classes (j : Fin D.m) :
        (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
      rw [← Nat.card_eq_fintype_card]
      exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
        (by grw [card_X, D.n_mono j.isLt.le])
    grw [Fintype.card_pi, Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  -- The value of the chain at `diag (y, 1)` is a sum over classes and translations.
  have h_chain :
      size D.m (ψ.val (D.borderU y)) ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
    unfold size at h_term ⊢
    rw [← hg, chainCombination_eq_sum hΨ.isJointlyInvariant]
    calc
      _ ≤ ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
          √(weylNormSq (σ ∘ kernelProduct (D.liftKernel (1 : D.Twist).toTameChar)
            (D.translateDatum t) φ.val (classPoints c g) D.m)) := by
        grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
        simp
      _ ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
        grw [h_term]
        simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        grw [h_count, h_coeff, mul_assoc]
  have h_rest : exp (70 * D.logX) + D.f * (D.m * D.halfGap) * log D.N +
      2 * (D.m * exp (30 * D.logX) + exp (60 * D.logX) + D.m * exp (50 * D.logX)) +
      32 * (D.f * D.a * D.logB) ≤ D.squareUnit / 2 := by
    have hf : (0 : ℝ) < D.f := by positivity
    have hf0 : 0 ≤ log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
    let logf (u : Bool) : D.HasLogBound u D.f (log (D.f : ℝ)) := by
      constructor
      cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
    exact D.le_of_hasLogBound (by
      clear_aux_decl
      clear * - D hf0
      grind (splits := 99) [D.scale_inequalities])
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  calc weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y)
    _ ≤ exp (D.x ^ 70 - (∑ τ : D.Φ, D.branchExponent τ : ℝ) * log D.N) *
        size D.m (ψ.val (D.borderU y)) ^ 2 := by
      rw [sq_sqrt (weylNormSq_nonneg _)]
      exact D.weylNormSq_restrictToY_le σ ψ y
    _ ≤ exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N) *
        (exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R)) ^ 2 := by
      grw [sum_branchExponent, h_chain]
    _ = exp (D.x ^ 70 - (#D.aPlaces * D.a - D.f * (D.m * D.halfGap)) * log D.N +
        2 * (D.m * D.x ^ 30 + (D.x ^ 60 +
          (D.m * D.x ^ 50 + (∑ j ∈ range D.m, D.rowSizeSum j) / 2 + B / 2)))) := by
      simp [R, ← exp_nat_mul, ← exp_sum, sum_add_distrib, ← sum_div, ← exp_half, ← exp_add]
    _ ≤ exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.squareUnit)) := by
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_square, D.chainSize_sub_le]

/-- Preserve the original prime remainder and divisibility gains with the smaller
archimedean cost for the untwisted composite lift. -/
theorem weylNormSq_compositeLift_square {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.squareUnit)) := by
  obtain ⟨Ψ', h_weak, h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, D.IsWeakChainDatum 1 Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift TameChar.one Ψ φ = restrictedChain TameChar.one Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_square h_weak hB y

#print axioms sum_rowSizeSum_square
#print axioms weylNormSq_restrictedChain_square
#print axioms weylNormSq_compositeLift_square

end New.Data
