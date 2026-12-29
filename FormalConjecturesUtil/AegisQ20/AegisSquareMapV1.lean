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

public import FormalConjecturesUtil.AegisQ20.AegisLevelFeeV1
public import FormalConjecturesUtil.AegisQ20.AegisThinPriceV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareArchV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Modified from Levent Alpöge's proof, readable edition by Anthropic, PBC,
Apache-2.0, lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
src/New/Reduction/ShortAndEnough.lean and New/UpperBound/Divisibility/LocalDivisibility.lean.
The existentially chosen errors cannot be replaced in just one inequality.
Use the same reduced jet loss at the rational scalar and the lattice,
with a separate colength price at the latter.
Keep the full source dimension in the index charge.
-/

noncomputable section
namespace New.Data
open Submodule Module Real Finset LevelPlaces.LevelForm Parameters
variable {P : Parameters} (D : Data P)

lemma thinAllowed_away {p : ℕ} (hN : p ≠ D.N) (h : chiK P.d p = 1 ∨ D.x₁ ≤ p) :
    D.thinAllowed p = 0 := by
  have hn : p ∉ D.smallNonsplitPrimes := by
    simp only [mem_filter,mem_range,Nat.lt_ceil]
    exact fun ⟨hp,_,hne⟩ => h.elim hne hp.not_ge
  rw [thinAllowed,ite_eq_right hn,ite_eq_right hN]

def squareExponent (l : ℕ) : ℤ := ⌊D.gain l - D.thinAllowed l⌋

def squareFactor : ℚ := ∏ l ∈ D.smallNonsplitPrimes ∪ {D.N}, (l : ℚ) ^ (-D.squareExponent l)

lemma squareFactor_pos : 0 < D.squareFactor :=
  prod_pos fun _ hl ↦ zpow_pos (mod_cast (D.prime_of_mem_smallNonsplitPrimes_union hl).pos) _

lemma log_squareFactor_le :
    log D.squareFactor ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.squareUnit + D.b := by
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
    _ ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.squareUnit + D.b := by
        grw [D.thinBudget_sum, D.thinBudget_le, sum_log_smallNonsplitPrimes_union_le]

lemma norm_squareFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.squareFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.squareExponent l) := by
  push_cast [squareFactor]
  rw [norm_prod, prod_eq_single l, norm_zpow]
  · intro p hp hpl
    have h_coprime : l.Coprime p :=
      (Nat.coprime_primes hl.out (D.prime_of_mem_smallNonsplitPrimes_union hp)).2 hpl.symm
    rw [norm_zpow, h_coprime.norm_natCast_eq_one, one_zpow]
  · -- If `l` is not in the product, then `g_l = 0`.
    rw [notMem_union, notMem_singleton]
    rintro ⟨h_notMem, hN⟩
    have h_cases : chiK P.d l = 1 ∨ D.x₁ ≤ l :=
      chiK_eq_one_or_le_of_notMem_smallNonsplitPrimes h_notMem
    simp [squareExponent, D.gain_eq_zero h_cases, D.thinAllowed_away hN h_cases]

def squarePoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  (D.squareFactor : ℂ) • D.projectedPoincare s

lemma normSqAt_squarePoincare (s : D.chosenGL) (φ : D.ramifiedSourceForms) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (D.squarePoincare s φ)).normSqAt σ =
      exp (2 * log D.squareFactor) * (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ := by
  have h_norm : ‖σ D.squareFactor‖ ^ 2 = exp (2 * log D.squareFactor) := by
    rw [two_mul, exp_add, exp_log (mod_cast D.squareFactor_pos), ← sq]
    simp
  simp only [squarePoincare, LinearMap.smul_apply, map_smul, normSqAt, mul_classSum, ← h_norm]
  exact congrArg _ (funext fun g ↦ weylNormSq_comp_smul _ σ _)

theorem square_span :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.squarePoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + 5 * D.squareUnit)} = ⊤ := by
  -- The short forms span the source, so it suffices to bound the lifts for a short form `φ`.
  refine eq_top_mono (span_mono ?_) D.span_isSquareShort_ramifiedSourceForms_eq_top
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
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.squareUnit with β_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_chain (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.squareUnit + β) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_square hΨ (h_size σ) g
  -- The passage from `z` to the target form `y = #Ḡ · e₀ s z` adds `x ^ 99`.
  have h_target :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤ exp (D.x ^ 99 + (D.squareUnit + β)) :=
    normSqAt_goodProjTranslate_le h_chain
  have h_error : D.x ^ 99 + 4 * D.squareUnit + 2 * D.b ≤ 5 * D.squareUnit := by
    linarith only [D.square_small]
  -- The positive rational number `c_B` adds `2 log c_B`, and the gains cancel.
  grw [D.normSqAt_squarePoincare, h_target, ← exp_add, exp_le_exp, β_def]
  linarith [D.log_squareFactor_le]

lemma range_squarePoincare (s : D.chosenGL) :
    (D.squarePoincare s).range = D.ramifiedSourceForms.map (D.goodPoincare s) := by
  simp [squarePoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp,
    D.squareFactor_pos.ne']

lemma squarePoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.1 ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.thinAllowed ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.squarePoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.1 := ι.place
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  -- As `g_l ≤ gain_l - err_l`, the form `B_ϑ φ` is `l ^ g_l` times an integral form.
  have h_gauge : GaugeLe 1 1
      (((ι.1 : ℕ) : ℂ) ^ (-D.squareExponent ι.1) • compositeLift ϑ.toTameChar Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  have h_norm : ‖ιₚ (D.squareFactor : ℂ)‖ = ‖ιₚ (((ι.1 : ℕ) : ℂ) ^ (-D.squareExponent ι.1))‖ := by
    simp [norm_squareFactor]
  -- With `z = c_ss⁻¹ 𝒫 φ`, the form `c_B ι_ϑ z = c_B B_ϑ φ` is integral at `ι`, as
  -- `v_ι(c_B) = -g_l`.
  have h_lift_mem :
      (D.squareFactor : ℂ) • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈
        integralForms ι.place := fun g ↦ by
    show weylGauge D.columnsY (D.lastEntry D.m) g ((D.squareFactor : ℂ) •
      (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ, weylGauge_smul, h_norm, ← weylGauge_smul]
    simpa using h_gauge g
  -- So is `Θ_ϑ s 𝔭 φ`, which is `c_B Θ_ϑ` of `#Ḡ` times the good part of a translate of `z`.
  have h_smul : D.Θ ϑ (D.squarePoincare s φ) =
      (D.squareFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) :=
    (D.Θ ϑ).map_smul _ _
  rw [h_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_lift_mem s

lemma indexLe_one_square (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.SourceForm * (31 * (D.f * D.a) * (D.logX₁ + Real.exp 1000))) := by
  -- This time the cost is tracked against the full source dimension.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.levelFee l)
    (fun l ↦ mul_nonneg (by positivity) (D.levelFee_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · simp only [mul_assoc _ (D.levelFee _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (D.levelFee_sum U) (by positivity)
  let : PadicPlace ι.1 := ι.place
  obtain ⟨j,S,hj,h_index,h_gauge⟩ :=
    level_colength (D:=D) (p:=ι.1)
  let A : D.ramifiedSourceForms →ₗ[ι.integers] D.targetForms :=
    (D.squarePoincare s).restrictScalars _
  let M : Submodule ι.integers D.ramifiedSourceForms :=
    D.integralSourceForms.comap (D.ramifiedSourceForms.subtype.restrictScalars _)
  have h_source : ColengthDvd M ((D.targetLattice.integralVectors ι).comap A) (ι.1 ^ j) :=
    h_index.comap _ le_rfl fun φ _ hφ ↦
      D.squarePoincare_mem_integralVectors s fun ϑ Ψ hΨ hQ ↦ h_gauge ϑ Ψ hΨ hQ φ hφ φ.prop
  have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  exact ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ Set.image_mono h_subset (hy i),
    h_source.map A le_sup_left (map_comap_le A _)⟩

theorem indexLe_many_square (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.SourceForm * (31 * (D.f * D.a) * (D.logX₁ + Real.exp 1000))) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ D.indexLe_one_square s) hy

#print axioms square_span
#print axioms range_squarePoincare
#print axioms indexLe_many_square
end New.Data
end
