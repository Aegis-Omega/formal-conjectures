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

public import FormalConjecturesUtil.AegisQ20.AegisMarkHeightV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareColumnsV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareArchV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareMapV1
public import FormalConjecturesUtil.AegisQ20.AegisMarkLocalV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreFeeV1

@[expose] public section

/-! # Keep one set of short columns through the index and covolume bounds. -/

/- AEGIS Ω, 27 December 2026. Same column counts and ramification operator. Adapted from AegisSquareColumnsV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Same prime remainder with smaller archimedean loss. Adapted from AegisSquareArchV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Change only height and size allowances. Adapted from AegisThinPriceV1, AegisSquareMapV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Same-rank balance, after AegisFibreFeeV1.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.style.openClassical false

section
noncomputable section
namespace New
open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial
namespace Data
open Representation Module Valued Subgroup

/-- Reserve the cost of all ramifying operators before constructing the short forms. -/
lemma span_isBandShort_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsShort (D.bandUnit.exp / 4 ^ D.f) φ.val} = ⊤ := by
  have h_boxes : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
  -- The base in `h_bound` is `shortBasisConst` for the rank `D.k` of `X_0` and the natural number
  -- `D.q₁ * P.d`, which lies in the different of `E`; `D.bandUnit` bounds its logarithm.
  have h_const : (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) =
      6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 := by
    simp [n]
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.bandUnit.exp := by
    have hf : (0 : ℝ) < D.f := by positivity
    have hf0 : 0 ≤ Real.log (D.f : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
    have hfU : Real.log (D.f : ℝ) ≤
        11 * D.logX + (Real.log D.logB / 5 + P.constantBound) := by
      refine (Real.log_le_iff_le_exp hf).2 ((le_abs_self _).trans ?_)
      exact D.hasLogUpper_iff.1 inferInstance
    let logf (u : Bool) : D.HasLogBound u D.f (Real.log (D.f : ℝ)) := by
      constructor
      cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
    exact Real.le_exp_of_log_le (D.le_of_hasLogBound (by
      clear_aux_decl
      clear * - D hf0 hfU
      grind (splits := 99) [D.scale_inequalities]))
  have h_rank : Fintype.card (D.X 0) = D.k := by rw [card_X, n, zero_mul, add_zero]
  refine New.span_isShort_eq_top D.classAut_levelX_zero_eq_bot P.conductor_mem_differentIdeal
    (Nat.add_le_add_left h_boxes _) ?_
  rw [le_div_iff₀' (by positivity), h_const, h_rank]
  exact h_bound

/-- The ramification operator costs a factor of four at each of the f places. -/
lemma span_isBandShort_ramifiedSourceForms_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.ramifiedSourceForms | IsShort D.bandUnit.exp (φ : D.SourceForm).val} = ⊤ := by
  -- The `Z`-short source forms span, and `∏ (1 - z_w)` makes them `4 ^ f Z`-short.
  let Z : ℝ := D.bandUnit.exp / 4 ^ D.f
  have h_maps : Set.MapsTo (D.ramifyingOp univ) {φ : D.SourceForm | IsShort Z φ.val}
      {φ : D.SourceForm | IsShort D.bandUnit.exp φ.val} := by
    intro φ hφ
    simpa [Z, card_piNPlaces, mul_div_cancel₀] using D.isShort_ramifyingOp univ hφ
  exact span_setOf_mem_eq_top_of_eq_range D.ramifiedSourceForms_eq_range D.span_isBandShort_eq_top
    h_maps

end Data
end New
end
end

section
open Finset Real
namespace New.Data
open Parameters Stirling

/-- The total excess of the row sizes fits into half the square allowance. -/
lemma sum_rowSizeSum_band {P : Parameters} (D : Data P) :
    ∑ j ∈ range D.m, D.rowSizeSum j ≤ D.chainSize + D.bandUnit / 2 := by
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
  have h_error : D.m * slack ≤ D.bandUnit / 2 := D.le_of_hasLogBound
  calc ∑ j ∈ range D.m, D.rowSizeSum j
      ≤ D.m * (main + slack) := by grw [sum_le_sum h_lift, sum_const, card_range, nsmul_eq_mul]
    _ ≤ D.chainSize + D.bandUnit / 2 := by
        grw [mul_add, h_error]
        simp only [main]
        grw [h_first, sub_le_self (D.k : ℝ) zero_le_one, chainSize]

/-- A weak chain datum suffices for the bound after restriction. -/
lemma weylNormSq_restrictedChain_band {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (restrictedChain TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.bandUnit)) := by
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
      32 * (D.f * D.a * D.logB) ≤ D.bandUnit / 2 := by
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
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.bandUnit)) := by
      refine exp_le_exp.2 ?_
      simp only [hx]
      push_cast
      linarith [D.sum_rowSizeSum_band, D.chainSize_sub_le]

/-- Preserve the original prime remainder and divisibility gains with the smaller
archimedean cost for the untwisted composite lift. -/
theorem weylNormSq_compositeLift_band {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (y : Gf D.E (D.Y D.m)) :
    weylNormSq (σ ∘ (compositeLift TameChar.one Ψ φ).val y) ≤
      exp (B + (D.mainAmount - D.m * D.totalRemainder +
        2 * ∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p + D.bandUnit)) := by
  obtain ⟨Ψ', h_weak, h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, D.IsWeakChainDatum 1 Ψ' ∧
      ∀ φ : D.SourceForm, compositeLift TameChar.one Ψ φ = restrictedChain TameChar.one Ψ' φ :=
    hΨ.exists_isWeakChainDatum_compositeLift_eq
  rw [h_eq φ]
  exact weylNormSq_restrictedChain_band h_weak hB y

end New.Data
end

section
noncomputable section
namespace New.Data
open Finset Real NumberField Space NeZero Subgroup
variable {P : Parameters} (D : Data P)

theorem thinBudget_band : D.thinBudget ≤ D.bandUnit := by
  unfold thinBudget bandUnit
  have hf : (0 : ℝ) < D.f := by positivity
  have hf0 : 0 ≤ log (D.f : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_iff_ne_zero.mpr (by exact_mod_cast hf.ne'))
  let logf (u : Bool) : D.HasLogBound u D.f (log (D.f : ℝ)) := by
    constructor
    cases u <;> simp [Real.exp_log hf, abs_of_pos hf]
  exact D.le_of_hasLogBound (by
    clear_aux_decl
    grind (splits := 99) [D.scale_inequalities])

lemma band_minor : D.x ^ 99 + 2 * D.b ≤ D.bandUnit := by
  unfold bandUnit
  exact D.le_of_hasLogBound

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

lemma log_squareFactor_band :
    log D.squareFactor ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.bandUnit + D.b := by
  have h_ne : ∀ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℝ) ^ (-D.squareExponent l) ≠ 0 := fun l hl ↦
    zpow_ne_zero _ (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hl).ne_zero)
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_gain : ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l =
      ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.gain l * log l := by
    refine sum_subset subset_union_left fun l hl hl_notMem ↦ ?_
    rw [mem_singleton.1 ((mem_union.1 hl).resolve_left hl_notMem),
      D.gain_eq_zero (.inr D.le_of_hasLogBound), zero_mul]
  calc log D.squareFactor = ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, -D.squareExponent l * log l := by
        push_cast [squareFactor, log_prod h_ne, log_zpow]
        rfl
    _ ≤ ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (-D.gain l + D.thinAllowed l + 1) * log l := by
        gcongr with l
        grw [squareExponent, ← Int.sub_one_lt_floor]
        linarith
    _ = -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, D.thinAllowed l * log l +
          ∑ l ∈ D.smallNonsplitPrimes ∪ {D.N}, log l := by
        simp only [h_gain, add_mul, neg_mul, one_mul, sum_add_distrib, sum_neg_distrib]
    _ ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.bandUnit + D.b := by
        grw [D.thinBudget_sum, D.thinBudget_band, sum_log_smallNonsplitPrimes_union_le]

theorem band_span :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.squarePoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + 5 * D.bandUnit)} = ⊤ := by
  -- The short forms span the source, so it suffices to bound the lifts for a short form `φ`.
  refine eq_top_mono (span_mono ?_) D.span_isBandShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · -- A short form is integral at every `ι`.
    let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, h_integral ι.1⟩
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTwist Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq 1
  set β : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.bandUnit with β_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.bandUnit + β) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_band hΨ (h_size σ) g
  -- The passage from `z` to the target form `y = #Ḡ · e₀ s z` adds `x ^ 99`.
  have h_target :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤ exp (D.x ^ 99 + (D.bandUnit + β)) :=
    normSqAt_goodProjTranslate_le h_chain
  have h_error : D.x ^ 99 + 4 * D.bandUnit + 2 * D.b ≤ 5 * D.bandUnit := by
    linarith only [D.band_minor]
  -- The positive rational number `c_B` adds `2 log c_B`, and the gains cancel.
  grw [D.normSqAt_squarePoincare, h_target, ← exp_add, exp_le_exp, β_def]
  linarith [D.log_squareFactor_band]

end New.Data
end
end

section
noncomputable section
namespace AegisOmega.Band
open New New.Data Module Real Finset Filter LevelPlaces.LevelForm Parameters AegisOmega.Discrete.Lift
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
variable {P : Parameters} (D : Data P)

theorem rank_charge :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.bandUnit) ≤
          D.targetDim * ((D.liftRate + 6) * D.bandUnit) := by
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hL : 0 < D.logB := HasLogBound.pos D
  let C := D.logB + 2 * D.logX₁
  have hmax : C ≤ 2 * D.logB := by unfold C; linarith only [D.logX₁_le_logB, hx₁]
  obtain ⟨t,hi,hf⟩ := D.square_cover_at (by unfold C; positivity) hmax
  have hscale : exp C = D.b * D.x₁ ^ 2 := by
    unfold C
    rw [exp_add, two_mul, exp_add, sq]
  rw [hscale] at hf
  let price : ℝ := D.mainAmount - D.m * D.totalRemainder + 5 * D.bandUnit
  let short : Set D.ramifiedSourceForms :=
    {v ∈ D.integralRamified | ∀ (i : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.squarePoincare i v)).normSqAt σ ≤ exp price}
  have hs : Submodule.span ℂ short = ⊤ := D.band_span
  let τ := (1 - 4 / (D.b * D.x₁ ^ 2)) * D.targetDim
  have ht : 0 < τ := by
    have h : 4 / (D.b * D.x₁ ^ 2) ≤ 2⁻¹ := D.le_of_hasLogBound
    exact mul_pos (by linarith only [h]) (Nat.cast_pos.mpr D.targetDim_pos)
  obtain ⟨k,u,he,hfree,hn,hmem⟩ :=
    @pick_images ↥D.ramifiedSourceForms ↥D.targetForms D.chosenGL
      (Module.addCommMonoidToAddCommGroup ℂ) (Module.addCommMonoidToAddCommGroup ℂ)
      _ _ _ D.squarePoincare t short hs
  rw [← he] at hf
  have hlarge : τ ≤ (k:ℝ) := hf
  refine ⟨k,Nat.cast_pos.mp (ht.trans_le hlarge),?_,?_⟩
  · change k ≤ finrank ℂ ↥D.targetForms
    exact_mod_cast hn
  have hindex := family_index D t (y:=u) (by
    intro j
    obtain ⟨i,hj,v,hv,e⟩ := hmem j
    exact ⟨i,hj,v,hv.1,e⟩)
  have hcov : D.targetLattice.CovolumeLe u (k * price) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun j σ => ?_
    obtain ⟨i,_,v,hv,e⟩ := hmem j
    rw [New.Data.normSqAt_targetLattice, ← e]
    exact hv.2 i σ
  have hlong := New.Data.band_long (D := D) hfree hlarge hindex hcov
  have hbill := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ 10 * (D.f * D.a:ℝ) by positivity)
  have hprice : 2 * C * 10 ≤ 1/2 * D.logB * exp 1000 := by
    have he : (80:ℝ) ≤ exp 1000 := by linarith only [Real.add_one_le_exp 1000]
    linarith only [hmax, mul_le_mul_of_nonneg_left he hL.le]
  have htotal := mul_le_mul_of_nonneg_right hprice
    (show 0 ≤ (D.targetDim : ℝ) * (D.f * D.a) by positivity)
  unfold price at hlong
  unfold bandUnit at hlong ⊢
  linarith only [hbill,hlong,htotal]

theorem signed_cost : D.m * D.totalRemainder ≤ (D.liftRate + 6) * (D.f * D.a * (D.logB * (Real.exp 1000))) := by
  obtain ⟨k,hk,hn,hbal⟩ := rank_charge D
  have hn' : (k:ℝ) ≤ D.targetDim := by exact_mod_cast hn
  have hL : 0 < D.logB := HasLogBound.pos D
  have hu : 0 ≤ D.bandUnit := by unfold bandUnit; positivity
  have hh : (D.liftRate + 6) * D.bandUnit ≤ D.mainAmount := by
    have ho : 275 * D.bandUnit ≤ D.mainAmount :=
      le_trans (show 275 * D.bandUnit ≤ D.x^4 * D.f * D.a by
        unfold bandUnit
        exact D.le_of_hasLogBound) D.le_mainAmount
    exact (mul_le_mul_of_nonneg_right (by linarith only [D.liftRate_le] : D.liftRate + 6 ≤ 275) hu).trans ho
  have hc : (D.liftRate + 6) * D.bandUnit ≤ D.mainAmount + 5 * D.bandUnit := by
    linarith only [hh,hu]
  change D.m * D.totalRemainder ≤ (D.liftRate + 6) * D.bandUnit
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith only [hbal,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hn')]

/-- Normalize the charge by the very same m that entered the determinant. -/
theorem root_cost :
    √D.x * D.totalRemainder ≤ (18) * D.bandUnit := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hu : 0 ≤ D.bandUnit := by unfold bandUnit; exact (HasLogBound.pos D).le
  have hc : (D.liftRate + 6) * √D.x ≤ (18) * D.m := by
    linarith only [D.liftRate_scaled, mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 6 by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D.m from HasLogBound.pos D)
  have h := signed_cost D
  change D.m * D.totalRemainder ≤ (D.liftRate + 6) * D.bandUnit at h
  linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg D.x),
    mul_le_mul_of_nonneg_right hc hu]

theorem fee_places {P : Parameters} (D : Data P)
    :
    √D.x * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x -
        primeRemainder P.d P.q₀ (exp D.logX₁)) +
        #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
    (18) * ((#D.aPlaces : ℝ) * (P.q₀.totient:ℝ) * (D.logB * (Real.exp 1000))) := by
  have h := root_cost D
  unfold bandUnit at h
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

end AegisOmega.Band
end
end
