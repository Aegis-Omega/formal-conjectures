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

public import FormalConjecturesUtil.AegisQ20.SplitDoubledV1
public import FormalConjecturesUtil.AegisQ20.AegisLevelFeeV1
public import FormalConjecturesUtil.AegisQ20.AegisTwoLogV1
public import FormalConjecturesUtil.AegisQ20.AegisSquareChainV1
public import FormalConjecturesUtil.AegisQ20.AegisFrameV1
public import FormalConjecturesUtil.AegisQ20.AegisScaleSixthV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Nonsplit fees with the actual rank deficit and dyadic rounding

Modified 21 Dec 2026 from Split 87 SplitIndexFeeV1, SplitIndexRankV1
and the AEGIS weighted proof AegisWeightedPrimeV1. The geometric input
is Levent Alpöge's proof, Anthropic readable edition, Apache 2.0 (72fead10).
The same chosen translates and same image family enter both terms.
-/
noncomputable section
namespace AegisOmega.FibreFee
open New New.Data Real Filter Finset
variable {P : Parameters}

def FeeCap (D : Data P) (κ : ℝ) : Prop :=
  ∀ U : Finset ℕ, ∑ p ∈ U, D.levelFee p * log p ≤
    κ * (D.f * D.a) * (D.logX₁ + Real.exp 1000)

/-- A finite test with the exact N cost. No limit or approximation here. -/
lemma from_cut (D : Data P) {κ : ℝ} (hk : 0 ≤ κ)
    (h : ∀ V : Finset ℕ, (∀ p ∈ V, (p:ℝ) < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1) →
      15 * (∑ p ∈ V, log p / p) + 1 ≤ κ * log D.x₁) : FeeCap D κ := by
  intro U
  let K : ℝ := D.f * D.a
  have hK : 0 ≤ K := by unfold K; positivity
  have hN : 0 < log D.N := HasLogBound.pos D
  have ht (p : ℕ) : D.levelFee p * log p ≤ K *
      (15 * (if p ∈ D.smallNonsplitPrimes then log p / p else 0) +
       if p = D.N then 1 else 0) := by
    by_cases he : p = D.N
    · rw [he,levelFee,ite_eq_left rfl,div_mul_cancel₀ _ hN.ne',ite_eq_left rfl]
      change K ≤ K * _
      apply le_mul_of_one_le_right hK
      have hlog := hN.le
      split <;> linarith only [div_nonneg hlog (Nat.cast_nonneg (α:=ℝ) D.N)]
    · rw [levelFee,ite_eq_right he,indexFee,ite_eq_right he,ite_eq_right he]
      unfold K
      apply le_of_eq
      split <;> ring
  have hU : (∑ p ∈ U, if p = D.N then (1:ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']
    split <;> norm_num
  have hC := h (U ∩ D.smallNonsplitPrimes) (fun p hp => by
    simpa [Nat.lt_ceil] using (mem_inter.mp hp).2)
  have hscale : log D.x₁ ≤ (D.logX₁ + Real.exp 1000) := by
    change log (exp D.logX₁) ≤ _
    rw [log_exp]
    exact le_add_of_nonneg_right (exp_pos _).le
  refine (sum_le_sum (fun p _ => ht p)).trans ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_ite_mem]
  calc
    _ ≤ K * (κ * log D.x₁) := mul_le_mul_of_nonneg_left
      ((add_le_add le_rfl hU).trans hC) hK
    _ ≤ K * (κ * (D.logX₁ + Real.exp 1000)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale hk) hK
    _ = _ := by unfold K; ring

/-- The threshold is uniform over ALL admitted data at the same x, not a chosen subsequence. -/
theorem cap_all (P : Parameters) {κ : ℝ} (hk : 15/2 < κ) :
    ∀ᶠ x : ℝ in atTop, ∀ D : Data P, D.x = x → FeeCap D κ := by
  have hd : P.d ≠ 2 := by
    have hc : P.q₀.Coprime P.d :=
      Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
    intro he
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hc
    rw [he] at hw
    norm_num at hw
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (AegisOmega.SplitFee.arithmetic_cap P.d hd hk)
  filter_upwards [eventually_ge_atTop Y] with x hx
  intro D he
  have hl : D.logX ≤ D.logX₁ := by
    linarith only [D.logX_le_logX₁,D.large_scales.1]
  have hxy : x ≤ D.x₁ := he ▸ (show D.x ≤ D.x₁ from exp_le_exp.mpr hl)
  exact from_cut D (by linarith) (hY D.x₁ (hx.trans hxy))

open New New.Data Module Real Finset LevelPlaces.LevelForm Parameters AegisOmega.Discrete.Lift
set_option synthInstance.maxHeartbeats 200000
variable (D : Data P)

lemma one_index {κ : ℝ} (hcap : FeeCap D κ) (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.SourceForm * (κ * (D.f * D.a) * (D.logX₁ + Real.exp 1000))) := by
  -- This time the cost is tracked against the full source dimension.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.levelFee l)
    (fun l ↦ mul_nonneg (by positivity) (D.levelFee_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · simp only [mul_assoc _ (D.levelFee _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (hcap U) (by positivity)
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
    h_source.map A le_sup_left (Submodule.map_comap_le A _)⟩

theorem family_index {κ : ℝ} (hcap : FeeCap D κ) (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.SourceForm * (κ * (D.f * D.a) * (D.logX₁ + Real.exp 1000))) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ one_index D hcap s) hy

theorem rank_charge {κ : ℝ} (hk₀ : 0 ≤ κ) (hcap : FeeCap D κ) :
    ∃ n : ℕ, 0 < n ∧ n ≤ D.targetDim ∧
      (n:ℝ) * (D.m * D.totalRemainder) +
        (D.targetDim - (n:ℝ)) * (D.mainAmount + 5 * D.squareUnit) ≤
          D.targetDim * ((D.liftRate + 6 + 2 * κ) * D.squareUnit) := by
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hL : 0 < D.logB := HasLogBound.pos D
  let C := D.logB + 2 * D.logX₁
  have hmax : C ≤ 2 * D.logB := by unfold C; linarith only [D.logX₁_le_logB, hx₁]
  obtain ⟨t,hi,hf⟩ := D.square_cover_at (by unfold C; positivity) hmax
  have hscale : exp C = D.b * D.x₁ ^ 2 := by
    unfold C
    rw [exp_add, two_mul, exp_add, sq]
  rw [hscale] at hf
  let price : ℝ := D.mainAmount - D.m * D.totalRemainder + 5 * D.squareUnit
  let short : Set D.ramifiedSourceForms :=
    {v ∈ D.integralRamified | ∀ (i : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.squarePoincare i v)).normSqAt σ ≤ exp price}
  have hs : Submodule.span ℂ short = ⊤ := D.square_span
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
  let κ' := min κ 31
  have hcap' : FeeCap D κ' := by
    unfold κ'
    rcases le_total κ 31 with h | h
    · rw [min_eq_left h]
      exact hcap
    · rw [min_eq_right h]
      exact D.levelFee_sum
  have hindex := family_index D hcap' t (y:=u) (by
    intro j
    obtain ⟨i,hj,v,hv,e⟩ := hmem j
    exact ⟨i,hj,v,hv.1,e⟩)
  have hcov : D.targetLattice.CovolumeLe u (k * price) := by
    refine TwistedLattice.covolumeLe_of_normSqAt_le fun j σ => ?_
    obtain ⟨i,_,v,hv,e⟩ := hmem j
    rw [New.Data.normSqAt_targetLattice, ← e]
    exact hv.2 i σ
  have hlong := New.Data.adaptive_long (D := D) hfree hlarge hindex hcov
  have hk' : 0 ≤ κ' := le_min hk₀ (by norm_num)
  have hbill := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ κ' * (D.f * D.a) * (D.logX₁ + Real.exp 1000) by positivity)
  have hprice : 2 * C * κ' ≤ (1/2 + 2 * κ) * D.logB := by
    have ht : κ' ≤ 31 := min_le_right _ _
    have hu : κ' ≤ κ := min_le_left _ _
    unfold C
    linarith only [mul_le_mul_of_nonneg_right ht hx₁.le,
      mul_le_mul_of_nonneg_right hu hL.le,D.logX₁_le_logB,hx₁]
  have htotal := mul_le_mul_of_nonneg_right hprice
    (show 0 ≤ (D.targetDim : ℝ) * (D.f * D.a) * (D.logX₁ + Real.exp 1000) by positivity)
  unfold price at hlong
  unfold squareUnit at hlong ⊢
  linarith only [hbill,hlong,htotal]

theorem signed_cost {κ : ℝ} (hk₀ : 0 ≤ κ) (h₃₁ : κ ≤ 31) (hcap : FeeCap D κ) : D.m * D.totalRemainder ≤ (D.liftRate + 6 + 2 * κ) * (D.f * D.a * (D.logB * (D.logX₁ + Real.exp 1000))) := by
  obtain ⟨k,hk,hn,hbal⟩ := rank_charge D hk₀ hcap
  have hn' : (k:ℝ) ≤ D.targetDim := by exact_mod_cast hn
  have hL : 0 < D.logB := HasLogBound.pos D
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hu : 0 ≤ D.squareUnit := by unfold squareUnit; positivity
  have hh : (D.liftRate + 6 + 2 * κ) * D.squareUnit ≤ D.mainAmount := by
    have ho : 275 * D.squareUnit ≤ D.mainAmount :=
      le_trans (show 275 * D.squareUnit ≤ D.x^4 * D.f * D.a by
        unfold squareUnit
        exact D.le_of_hasLogBound) D.le_mainAmount
    exact (mul_le_mul_of_nonneg_right (by linarith only [h₃₁,D.liftRate_le] : D.liftRate + 6 + 2 * κ ≤ 275) hu).trans ho
  have hc : (D.liftRate + 6 + 2 * κ) * D.squareUnit ≤ D.mainAmount + 5 * D.squareUnit := by
    linarith only [hh,hu]
  change D.m * D.totalRemainder ≤ (D.liftRate + 6 + 2 * κ) * D.squareUnit
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith only [hbal,mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hn')]


/-- Normalize the charge by the very same m that entered the determinant. -/
theorem root_cost {κ : ℝ} (hk₀ : 0 ≤ κ) (h₃₁ : κ ≤ 31) (hcap : FeeCap D κ) :
    √D.x * D.totalRemainder ≤ (18 + 2 * κ) * D.squareUnit := by
  have hm : √D.x ≤ D.m := sqrt_le_iff.mpr ⟨by positivity, D.m_sq_mem_Icc.1⟩
  have hu : 0 ≤ D.squareUnit := by unfold squareUnit; exact (HasLogBound.pos D).le
  have hc : (D.liftRate + 6 + 2 * κ) * √D.x ≤ (18 + 2 * κ) * D.m := by
    linarith only [D.liftRate_scaled, mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 6 + 2 * κ by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D.m from HasLogBound.pos D)
  have h := signed_cost D hk₀ h₃₁ hcap
  change D.m * D.totalRemainder ≤ (D.liftRate + 6 + 2 * κ) * D.squareUnit at h
  linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg D.x),
    mul_le_mul_of_nonneg_right hc hu]

theorem fee_places {P : Parameters} (D : Data P)
    {κ : ℝ} (hk₀ : 0 ≤ κ) (h₃₁ : κ ≤ 31) (hcap : FeeCap D κ) :
    √D.x * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x -
        primeRemainder P.d P.q₀ (exp D.logX₁)) +
        #D.aPlaces * primeRemainder P.d 1 (exp D.logX₁)) ≤
    (18 + 2 * κ) * ((#D.aPlaces : ℝ) * (P.q₀.totient:ℝ) * (D.logB * (D.logX₁ + Real.exp 1000))) := by
  have h := root_cost D hk₀ h₃₁ hcap
  unfold squareUnit at h
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  apply le_of_mul_le_mul_left _ ha
  rw [D.totalRemainder_eq,D.f_eq_card_aPlaces_mul,Nat.cast_mul] at h
  unfold x₁ at h
  exact (le_of_eq (by ring)).trans (h.trans (le_of_eq (by ring)))

theorem fee_scaled {P : Parameters} (D : Data P)
    {κ : ℝ} (hk₀ : 0 ≤ κ) (h₃₁ : κ ≤ 31) (hcap : FeeCap D κ)
    (hU : D.x * primeRemainder P.d P.q₀ (exp D.logX₁) ≤ 1)
    (hV : -(D.x * primeRemainder P.d 1 (exp D.logX₁)) ≤ 1) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      (18 + 2 * κ) * (P.q₀.totient:ℝ) * (D.logB^2*(D.logX₁ + Real.exp 1000)) * √D.x + (1 + D.logB) := by
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hA : (0:ℝ) < #D.aPlaces := by
    rw [D.card_aPlaces, towerDeg]
    positivity
  have hB : (0:ℝ) < #D.bPlaces := pos_of_mul_pos_left (hA.trans_le hcard) hL.le
  -- Reuse the old scaling lemma with an exact rescaling of Z.
  have hx₁ : 0 < D.logX₁ := HasLogBound.pos D
  have hZ : 0 ≤ ((18 + 2 * κ)/275:ℝ) * (D.logX₁ + Real.exp 1000) := by positivity
  have hh := normalize_sixth _ hA.le hB (HasLogBound.pos D) hL.le hZ
    (Nat.cast_nonneg P.q₀.totient) hcard le_rfl hU hV
    (R := primeRemainder P.d P.q₀ D.x) (by
      apply (fee_places D hk₀ h₃₁ hcap).trans
      exact le_of_eq (by ring))
  exact hh.trans (le_of_eq (by ring))

#print axioms from_cut
#print axioms cap_all
#print axioms one_index
#print axioms family_index
#print axioms rank_charge
#print axioms signed_cost
#print axioms root_cost
#print axioms fee_places
#print axioms fee_scaled
end AegisOmega.FibreFee
end
