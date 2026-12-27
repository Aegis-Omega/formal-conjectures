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

public import FormalConjecturesUtil.AegisQ20.AegisFibreFeeV1
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! # An odd return, a summable prime weight and the finite index estimate. -/

/- AEGIS Ω, 27 December 2026. Restriction to the class-one fibre.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Adapted from New/UpperBound/Divisibility/MarkOperator.lean.
Sections derived from lsernau/grh-lean @ 72fead10, Copyright 2026 Anthropic, PBC.
Apache-2.0. Adapted to FormalConjecturesUtil.AegisQ20.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. From single operator to an m-fold product. Based on AegisColengthV1.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. A uniform weighted cutoff for positive measures of linear mass.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. One uniform bound for every prime, retaining the original thinAllowed.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Colength with no log x₁ in the bill. The level N is paid once.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Twisted-lattice index, derived from AegisFibreFeeV1.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option linter.style.openClassical false

section
noncomputable section
namespace New.Data
open Module Finset Submodule Real
open scoped Classical
variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

open Parameters

/-- The return to class one takes an odd number of steps. It exchanges the
marked side and its conjugate. The map need not itself have order two. -/
theorem IsMarked.return_map (h : D.IsMarked Λ) (σ : D.Φ) :
    let g := D.placeOfInt (-p) ^ D.o₀ p
    (g * σ ∈ D.aPlaces ↔ σ ∈ D.aPlaces) ∧
    inducedPlace (p:=p) (D:=D) (g * σ) = star (inducedPlace (p:=p) (D:=D) σ) := by
  dsimp only
  constructor
  · have hor : P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))
        (D.placeOfInt (-p)) ^ D.o₀ p = 1 := by
      rw [o₀, pow_orderOf_eq_one]
    simp only [aPlaces,mem_filter,mem_univ,true_and,map_mul,map_pow,hor,one_mul]
  · have hm : D.placeOfInt (-p) ^ D.o₀ p = D.placeOfInt (-(p:ℤ) ^ D.o₀ p) := by
      rw [placeOfInt, placeOfInt_pow,h.isExceptional.odd_o₀.neg_pow]
    rw [hm]
    exact D.inducedPlace_neg_pow_mul_of_odd h.isExceptional.chiK_eq_neg_one
      h.isExceptional.odd_o₀ σ

/-- For an arbitrary mark its footprint is at most half of the a-places.
For a full mark equality holds. -/
theorem IsMarked.half (h : D.IsMarked Λ) :
    2 * #(D.aPlaces ∩ placesInducing Λ) ≤ #D.aPlaces ∧
    (D.IsFullMark Λ → 2 * #(D.aPlaces ∩ placesInducing Λ) = #D.aPlaces) := by
  let S := D.aPlaces ∩ placesInducing Λ
  let g := D.placeOfInt (-p) ^ D.o₀ p
  have hi : Function.Injective (g * ·) := fun _ _ e => mul_left_cancel e
  have hn (τ : D.Φ) : τ ∈ S ↔ τ ∈ D.aPlaces ∧ inducedPlace (p:=p) (D:=D) τ ∈ Λ := by
    simp [S,placesInducing]
  have hs := card_sdiff_add_card_eq_card (show S ⊆ D.aPlaces from inter_subset_left)
  have hl : #S ≤ #(D.aPlaces \ S) := by
    refine card_le_card_of_injOn (g * ·) ?_ hi.injOn
    intro τ ht
    obtain ⟨ht₀,ht₁⟩ := (hn _).mp ht
    refine mem_sdiff.mpr ⟨(h.return_map τ).1.mpr ht₀,fun he => ?_⟩
    have hmem := ((hn _).mp he).2
    exact h.star_notMem _ ht₁ ((h.return_map τ).2 ▸ hmem)
  change 2 * #S ≤ #D.aPlaces ∧ (D.IsFullMark Λ → 2 * #S = #D.aPlaces)
  refine ⟨by omega,fun hf => ?_⟩
  have hu : #(D.aPlaces \ S) ≤ #S := by
    refine card_le_card_of_injOn (g * ·) ?_ hi.injOn
    intro τ ht
    obtain ⟨ht₀,ht₁⟩ := mem_sdiff.mp ht
    refine (hn _).mpr ⟨(h.return_map τ).1.mpr ht₀,?_⟩
    have hstar := (hf.mem_or_star_mem _ ht₀).resolve_left fun e => ht₁ ((hn _).mpr ⟨ht₀,e⟩)
    exact (h.return_map τ).2.symm ▸ hstar
  omega

theorem IsMarked.paired_cost (h : D.IsMarked Λ) :
    2 * #Λ ≤ #D.aPlaces ∧
    2 * (∑ l ∈ Λ, D.heckeScalingExponent l) ≤ D.a * #D.aPlaces ∧
    (D.IsFullMark Λ → 2 * (∑ l ∈ Λ, D.heckeScalingExponent l) = D.a * #D.aPlaces) := by
  have hs : #Λ ≤ #(D.aPlaces ∩ placesInducing Λ) := by
    refine card_le_card_of_surjOn (D.inducedPlace (p:=p)) ?_
    intro l hl
    obtain ⟨τ,hτ,he⟩ := h.induced_by_aPlace l hl
    exact ⟨τ,mem_inter.mpr ⟨hτ,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hl⟩⟩,he⟩
  rw [sum_heckeScalingExponent,mul_left_comm]
  exact ⟨(Nat.mul_le_mul_left 2 hs).trans h.half.1,Nat.mul_le_mul_left _ h.half.1,
    fun hf => congrArg (D.a * ·) (h.half.2 hf)⟩

end New.Data
end
end

section
noncomputable section
namespace New.Data
open Finset ZMod Nat Columns Parameters RingHom Module Real IsLocalization AtPrime NumberField

def bandWeight {P : Parameters} (D : Data P) (p : ℕ) : ℝ :=
  1 / (max (D.m:ℝ) p)^2 + 1 / (D.m ^ 2 * p)

/-- Increase the precision without changing the block rank. -/
theorem band_large {P : Parameters} (D : Data P) {N : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O) (h13 : 13 ≤ T.p)
    (hp : T.p < D.x₁) (hfrobExp_pos : 0 < T.frobExp)
    (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p)
    (hN_le : N ≤ Fintype.card D.Φ) (hm_le : D.m ≤ T.frobExp * N) :
    T.IsLargeDegree D.k D.a (D.ceilLogLifts T.p) (1 / (D.m ^ 3 * D.f)) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  have hq : T.q = T.p ^ (T.frobExp * N) := (pow_mul _ _ _).symm
  refine
    { block_pos := hfrobExp_pos.trans_le hfrobExp_le
      two_mul_block_le := D.nat_le_of_hasLogBound
      proportion_pos := one_div_pos.2 (HasLogBound.pos D)
      proportion_le_one := D.le_of_hasLogBound
      degree_pow_le := ?_
      le_degree := ?_ }
  · -- `q = p ^ (frobExp * N) ≥ 3 ^ m ≥ exp m ≥ exp (logB * 5)`
    have h_three : 3 ^ D.m ≤ T.q := by
      rw [hq]
      exact (Nat.pow_le_pow_right (by norm_num) hm_le).trans (Nat.pow_le_pow_left (by lia) _)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    calc (D.a : ℝ) ^ 4 ≤ exp (D.logB * 5) := D.le_of_hasLogBound
      _ ≤ exp 1 ^ D.m := (exp_le_exp.2 D.le_of_hasLogBound).trans_eq (exp_one_pow _).symm
      _ ≤ 3 ^ D.m := by grw [exp_one_lt_three.le]
      _ ≤ T.q := mod_cast h_three
  · -- `log q ≤ frobExp N log x₁` and `T.P ^ (3 * ceilLogLifts p) ≤ √b`, since `p < x₁`.
    -- The final bound compares magnitudes; it uses `hfrobExp_upper` and `hN_upper`.
    have hfrobExp_upper : D.HasLogUpper T.frobExp (Real.log D.logX₁) :=
      D.hasLogUpper_of_le hfrobExp_le
    have hN_upper : D.HasLogUpper N (11 * D.logX + (Real.log D.logB / 5 + P.constantBound)) :=
      D.hasLogUpper_of_le hN_le
    have h_logX₁ : 0 < D.logX₁ := HasLogBound.pos D
    have h_log : Real.log T.q ≤ T.frobExp * N * D.logX₁ := by
      rw [hq, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      gcongr
      exact (log_le_iff_le_exp (by positivity)).2 hp.le
    have h_pow : (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) ≤ √D.b := by
      have h_exp : T.frobExp * (3 * D.ceilLogLifts T.p) ≤ 3 * l₀ D.towerExp ^ 2 := by
        grw [hfrobExp_le, (ceilLogLifts_le_l₀ : D.ceilLogLifts T.p ≤ l₀ D.towerExp), sq,
          mul_left_comm]
      calc (D.x₁ ^ T.frobExp) ^ (3 * D.ceilLogLifts T.p) = D.x₁ ^
             (T.frobExp * (3 * D.ceilLogLifts T.p)) :=
            (pow_mul _ _ _).symm
        _ ≤ D.x₁ ^ (3 * l₀ D.towerExp ^ 2) := pow_le_pow_right₀ (one_le_exp h_logX₁.le) h_exp
        _ ≤ √D.b := D.x₁_pow_le_sqrt_b
    calc ((N : ℝ) * D.k * Real.log T.q / (1 / (D.m ^ 3 * D.f))) ^ 5 *
          (T.P : ℝ) ^ (3 * D.ceilLogLifts T.p)
        ≤ ((N : ℝ) * D.k * (T.frobExp * N * D.logX₁) / (1 / (D.m ^ 3 * D.f))) ^ 5 * √D.b := by
          grw [h_log, T.p.cast_pow, hp, h_pow]
      _ ≤ (D.a : ℝ) := D.le_of_hasLogBound

/-- Charge the first term to the larger side of the cutoff. -/
theorem band_divisor {P : Parameters} (D : Data P) {N ℓ : ℕ} [NeZero N] {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O)
    (hfrobExp_pos : 0 < T.frobExp) (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p) (hℓ : ℓ + ℓ = N) :
    3 * T.divisorConstant D.k D.a (D.ceilLogLifts T.p) ≤ 6 * (D.a * ℓ : ℕ) * D.bandWeight T.p := by

  have : Fact T.p.Prime := ⟨T.prime⟩
  set r : ℕ := D.ceilLogLifts T.p
  have hp_pos : (0 : ℝ) < T.p := mod_cast T.prime.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hk_pos : (0 : ℝ) < D.k := HasLogBound.pos D
  have hp_le : T.p ≤ T.P := Nat.le_self_pow hfrobExp_pos.ne' T.p
  have hP_pos : (0 : ℝ) < T.P := hp_pos.trans_le (mod_cast hp_le)
  have h_first : max D.m T.p ≤ T.P ^ r :=
    max_le ((le_pow_clog T.prime.one_lt D.m).trans (Nat.pow_le_pow_left hp_le _))
      (hp_le.trans (Nat.le_self_pow (hfrobExp_pos.trans_le hfrobExp_le).ne' _))
  have hh : max (D.m:ℝ) T.p ^ 2 ≤ (T.P:ℝ) ^ (2*r) := by
    rw [mul_comm, pow_mul]
    gcongr
    exact_mod_cast h_first
  have h_second : (r ^ 2 / (D.k * T.P) : ℝ) ≤ 1 / (D.m ^ 2 * T.p) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_assoc]
    exact mul_le_mul (D.le_of_hasLogBound : (r ^ 2 * D.m ^ 2 : ℝ) ≤ D.k)
      (mod_cast hp_le) hp_pos.le hk_pos.le
  calc 3 * T.divisorConstant D.k D.a r
    _ = 3 * (N * D.a * (1 / T.P ^ (2 * r) + r ^ 2 / (D.k * T.P))) := by
        rw [FrobeniusCycle.divisorConstant]
    _ ≤ 3 * (N * D.a * D.bandWeight T.p) := by
        unfold bandWeight
        gcongr
    _ = 6 * (D.a * ℓ : ℕ) * D.bandWeight T.p := by
        rw [show (N : ℝ) = ℓ + ℓ by exact_mod_cast hℓ.symm]
        push_cast
        ring

theorem IsMarked.band_operator {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j₀ : ℕ)
    {l : FinPlace D.E} (hl : l ∈ Λ) :
    IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
      ((6 * D.heckeScalingExponent l * D.bandWeight p + 1 / (D.m ^ 3 * D.f) * j₀) *
        finrank ℂ D.SourceForm) := by
  classical
  -- The a-places that induce `l` or `star l` form one orbit `t` under the place named by `-p ^ o₀`.
  -- Apply the bound for the edge Hecke operator to the Frobenius cycle of this orbit.
  have h_orbits : D.HasExceptionalOrbits p := hΛ.isExceptional.hasExceptionalOrbits
  have h_odd : Odd (D.o₀ p) := h_orbits.odd_o₀
  obtain ⟨hp_lt, h_nonsplit⟩ : D.IsSmallNonsplit p := hΛ.isSmallNonsplit
  obtain ⟨τ, hτ, hτl⟩ : ∃ τ ∈ D.aPlaces, inducedPlace τ = l := hΛ.induced_by_aPlace l hl
  set N : ℕ := orderOf (D.placeOfInt (-p) ^ D.o₀ p) with hN_def
  have hN : orderOf (D.placeOfInt (-p)) = D.o₀ p * N := by
    have h_dvd : D.o₀ p ∣ orderOf (D.placeOfInt (-p)) := orderOf_map_dvd _ _
    rw [hN_def, orderOf_pow_of_dvd h_odd.pos.ne' h_dvd, Nat.mul_div_cancel' h_dvd]
  have : NeZero N := .of_pos (orderOf_pos _)
  obtain ⟨t, ht_inj, ht_succ, ht_range⟩ : ∃ t : ZMod N → D.Φ, t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = D.placeOfInt (-p ^ D.o₀ p) * t i) ∧
      ∀ σ : D.Φ, σ ∈ Set.range t ↔
        σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l) := by
    simpa only [hτl] using D.exists_orbit_of_mem_aPlaces hΛ.isExceptional.chiK_eq_neg_one h_odd hτ
  have ht_ind (i : ZMod N) : inducedPlace (t i) = l ∨ inducedPlace (t i) = star l :=
    ((ht_range _).1 ⟨i, rfl⟩).2
  obtain ⟨T, hT_p, hT_o₀, hT_even, hT_ι⟩ :
      ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
        T.p = p ∧ T.frobExp = D.o₀ p ∧
        (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
        ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) :=
    hΛ.exists_frobeniusCycle hl hN ht_succ ht_ind
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using not_isUnit_natCast_embValRing
  have hι (i : ZMod N) (x : l.valuationSubringAtPrime D.E) :
      T.embedding i x = (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd D.E)) x := by
    simp only [hT_ι, hT_even, coe_letterEmbedding, embeddingToward]
  have h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} := by
    have h_image : {σ ∈ D.aPlaces | inducedPlace σ = l} = image t {i : ZMod N | T.isEven i} := by
      ext σ
      simp only [mem_filter, mem_image, mem_univ, true_and, hT_even]
      constructor
      · rintro ⟨hσ_top, hσ_ind⟩
        obtain ⟨i, rfl⟩ : σ ∈ Set.range t := (ht_range σ).2 ⟨hσ_top, .inl hσ_ind⟩
        exact ⟨i, hσ_ind, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨((ht_range (t i)).1 ⟨i, rfl⟩).1, hi⟩
    rw [heckeScalingExponent, h_image, card_image_of_injective _ ht_inj]
  have hfrobExp_pos : 0 < T.frobExp := h_odd.pos.trans_eq hT_o₀.symm
  have hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p := by
    simpa only [hT_o₀, hT_p] using h_orbits.o₀_le_ceilLogLifts
  have h_large : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 3 * D.f)) := by
    have hm : D.m ≤ T.frobExp * N :=
      (le_of_dvd (orderOf_pos _) h_orbits.m_dvd_orderOf).trans_eq (by rw [hN, hT_o₀])
    have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out h_nonsplit
    rw [← hT_p] at h13 hp_lt
    simpa only [hT_p] using
      D.band_large T h13 hp_lt hfrobExp_pos hfrobExp_le orderOf_le_card_univ hm
  have h_cost : 3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤
      6 * D.heckeScalingExponent l * D.bandWeight p := by
    simpa only [hT_p, h_exponent] using
      D.band_divisor T hfrobExp_pos hfrobExp_le T.card_isEven_add_self
  -- The constant of the Frobenius cycle is at most the stated one.
  obtain ⟨h_stable, i, hi, h_index⟩ :
      IsOntoUpToColength (p : embValRing) D.integralSourceForms j₀ (hΛ.scaledHeckeOperator ⟨l, hl⟩)
        ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + 1 / (D.m ^ 3 * D.f) * j₀) *
          finrank ℂ D.SourceForm) := by
    simpa only [hT_p] using Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle hΛ hl
      l.valuationSubringAtPrime_eq_valuationSubring T h_nonunit hT_p (.ofInjective t ht_inj)
      ht_range hι h_exponent h_large j₀
  exact ⟨h_stable, i, hi.trans (by grw [h_cost]), h_index⟩

end New.Data
end
end

section
noncomputable section
namespace New.Data
open Module Finset Submodule Real
open scoped Classical
variable {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
  {Λ : Finset (FinPlace D.E)}

def bandBill (D : Data P) (p : ℕ) : ℝ :=
  3 * (D.m / (max (D.m:ℝ) p)^2) + 5 / (D.m * p)

lemma bandBill_nonneg (D : Data P) (p : ℕ) : 0 ≤ D.bandBill p := by
  unfold bandBill
  positivity

lemma IsMarked.band_weight (hΛ : D.IsMarked Λ) :
    D.m * ∑ l ∈ Λ, (6 * D.heckeScalingExponent l * D.bandWeight p +
      1 / (D.m ^ 3 * D.f) * D.collisionExponent p : ℝ) ≤
      (#D.aPlaces:ℝ) * D.a * D.bandBill p := by
  have hp_pos : (0 : ℝ) < p := mod_cast hp.1.pos
  have hm_pos : (0 : ℝ) < D.m := HasLogBound.pos D
  have hf_pos : (0 : ℝ) < D.f := HasLogBound.pos D
  have hsum : 2 * (∑ l ∈ Λ, D.heckeScalingExponent l : ℕ) ≤
      (D.a:ℝ) * #D.aPlaces := by exact_mod_cast hΛ.paired_cost.2.1
  have hcard : 2 * (#Λ:ℝ) ≤ #D.aPlaces := by exact_mod_cast hΛ.paired_cost.1
  have he : (D.collisionExponent p:ℝ) ≤ 2 * D.m * D.f * D.a / p + 1 := by
    rw [collisionExponent]
    exact (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)
  have hp_size : D.HasLogUpper p D.logX₁ :=
    D.hasLogUpper_of_le_of_nonneg hΛ.isSmallNonsplit.1.le p.cast_nonneg
  have hx : (p:ℝ) / D.m ≤ D.f * D.a := D.le_of_hasLogBound
  have hx' : (p:ℝ) ≤ D.f * D.a * D.m := (div_le_iff₀ hm_pos).mp hx
  have hmax : 0 < max (D.m:ℝ) p := lt_of_lt_of_le hm_pos (le_max_left _ _)
  have hw : 0 ≤ D.bandWeight p := by unfold bandWeight; positivity
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ = D.m * (6 * (2 * (∑ l ∈ Λ, D.heckeScalingExponent l : ℕ) : ℝ) * D.bandWeight p +
        (2 * #Λ) * (1 / (D.m ^ 3 * D.f) * D.collisionExponent p)) := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_sum]
          ring
    _ ≤ D.m * (6 * (D.a * #D.aPlaces : ℝ) * D.bandWeight p +
        (#D.aPlaces:ℝ) * (1 / (D.m ^ 3 * D.f) * (2 * D.m * D.f * D.a / p + 1))) := by
          gcongr
    _ ≤ _ := by
          unfold bandWeight bandBill
          have hg : (p:ℝ) * #D.aPlaces ≤ D.f * D.a * D.m * #D.aPlaces :=
            mul_le_mul_of_nonneg_right hx' (by positivity)
          have hg' := mul_le_mul_of_nonneg_right hg (sq_nonneg (max (D.m:ℝ) p))
          field_simp
          linarith only [hg',show 0 ≤ (p:ℝ) * #D.aPlaces * (max (D.m:ℝ) p)^2 by positivity]

theorem IsMarked.band_colength (hΛ : D.IsMarked Λ) :
    IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      ((Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^ D.m)
        ((#D.aPlaces:ℝ) * D.a * D.bandBill p * finrank ℂ D.SourceForm) := by
  -- Exponents add under products, and `Y ^ m` is the product over `m` copies of `Λ`.
  let L : List Λ := (List.replicate D.m Λ.attach.toList).flatten
  let cost (l : FinPlace D.E) : ℝ :=
    6 * D.heckeScalingExponent l * D.bandWeight p + 1 / (D.m ^ 3 * D.f) * D.collisionExponent p
  have h_onto : IsOntoUpToColength ↑p D.integralSourceForms (D.collisionExponent p)
      (L.map hΛ.scaledHeckeOperator).prod (L.map fun l : Λ ↦ cost l * finrank ℂ D.SourceForm).sum :=
    IsOntoUpToColength.prod L fun l _ ↦ hΛ.band_operator
      (D.collisionExponent p) l.2
  have h_prod :
      (L.map hΛ.scaledHeckeOperator).prod = (Λ.attach.toList.map hΛ.scaledHeckeOperator).prod ^
        D.m := by
    simp [L]
  have h_cost : (L.map fun l : Λ ↦ cost l * finrank ℂ D.SourceForm).sum =
      (D.m * ∑ l ∈ Λ, cost l) * finrank ℂ D.SourceForm := by
    rw [← Λ.sum_attach, mul_assoc, sum_mul, ← sum_map_toList]
    simp [L, List.sum_flatten]
  rw [h_prod, h_cost] at h_onto
  obtain ⟨h_stable, c, hc, h_index⟩ := h_onto
  exact ⟨h_stable, c, hc.trans
    (mul_le_mul_of_nonneg_right hΛ.band_weight (Nat.cast_nonneg _)),
      h_index⟩

end New.Data
end
end

section
namespace AegisOmega.Band
open Real Finset
noncomputable section

/-- Discrete Abel bound. The defect is retained in the induction, including
the boundary n=m. The normalizing constant 2 is asymptotically sharp for
general positive measures with this linear mass bound. -/
theorem cutoff {U : Finset ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, ∑ p ∈ U with p ≤ n, f p ≤ C * n) (m : ℕ) (hm : 0 < m) :
    ∑ p ∈ U, m / (max (m:ℝ) p)^2 * f p ≤ 2*C := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  let V (n : ℕ) := U.filter (· ≤ n)
  let g (p : ℕ) := m / (max (m:ℝ) p)^2 * f p
  let mass (n : ℕ) := ∑ p ∈ V n, f p
  have slack (n : ℕ) : 0 ≤ C*n - mass n := sub_nonneg.mpr (h n)
  have bound (n : ℕ) (hn : m ≤ n) :
      ∑ p ∈ V n, g p + (m / (n:ℝ)^2) * (C*n - mass n) ≤ C*(2 - m / (n:ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h_eq : ∑ p ∈ V m, g p = (m / (m:ℝ)^2) * mass m := by
        rw [show mass m = ∑ p ∈ V m, f p from rfl,mul_sum]
        refine sum_congr rfl (fun p hp => ?_)
        have hp' : (p:ℝ) ≤ m := by exact_mod_cast (mem_filter.mp hp).2
        unfold g
        rw [max_eq_left hp']
      rw [h_eq]
      apply le_of_eq
      field_simp
      ring
    | succ n hn ih =>
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le hn
      let w := m / ((n+1:ℕ):ℝ)^2
      have he : ∑ p ∈ V (n+1), (g p - w * f p) = ∑ p ∈ V n, (g p - w * f p) := by
        symm
        refine sum_subset (by
          intro p hp
          exact mem_filter.mpr ⟨(mem_filter.mp hp).1,Nat.le_succ_of_le (mem_filter.mp hp).2⟩) ?_
        intro p hp hp'
        have hh := mem_filter.mp hp
        have hne : ¬ p ≤ n := fun hl => hp' (mem_filter.mpr ⟨hh.1,hl⟩)
        have hpn : p = n+1 := Nat.le_antisymm hh.2 (Nat.lt_of_not_ge hne)
        have hp' : (m:ℝ) ≤ p := by exact_mod_cast hn.trans ((Nat.lt_of_not_ge hne).le)
        unfold g w
        rw [max_eq_right hp',hpn,sub_self]
      simp only [sum_sub_distrib,← mul_sum] at he
      change _ - w * mass (n+1) = _ - w * mass n at he
      have hw : w ≤ m / (n:ℝ)^2 := by unfold w; gcongr; omega
      have hd : w ≤ m / (n:ℝ) - m / ((n+1:ℕ):ℝ) := by
        unfold w
        push_cast
        field_simp
        nlinarith only [hm']
      have hcw : w * (C*((n+1:ℕ):ℝ)) = w * (C*n) + w*C := by push_cast;ring
      linarith only [he,hcw,ih,mul_le_mul_of_nonneg_right hw (slack n),
        mul_le_mul_of_nonneg_right hd hc]
  let n := max m (U.sup id)
  have hv : V n = U := filter_true_of_mem fun p hp =>
    (show p ≤ U.sup id from le_sup (f:=id) hp).trans (le_max_right ..)
  have hh := bound n (le_max_left ..)
  rw [hv] at hh
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (slack n))).trans
    (hh.trans (by
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc))

theorem prime_cutoff (U : Finset ℕ) (hU : ∀ p ∈ U, p.Prime) (m : ℕ) (hm : 0 < m) :
    ∑ p ∈ U, m / (max (m:ℝ) p)^2 * log p ≤ 2*log 4 := by
  apply cutoff (f:=fun p => log p) (Real.log_nonneg (by norm_num)) _ m hm
  intro n
  refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n))
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hu,hl⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le p,hl⟩,hU _ hu⟩
  · intro p hp _
    exact log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)

end
end AegisOmega.Band
end

section
noncomputable section
namespace New.Data
open Module Finset Submodule Real
open scoped Classical
variable {P : Parameters}

def bandFee (D : Data P) (p : ℕ) : ℝ :=
  if p = D.N then D.f * D.a / Real.log D.N
  else if p ∈ D.smallNonsplitPrimes then (#D.aPlaces:ℝ) * D.a * D.bandBill p else 0

lemma bandFee_nonneg (D : Data P) (p : ℕ) : 0 ≤ D.bandFee p := by
  have hN : 0 < Real.log D.N := HasLogBound.pos D
  have hb := D.bandBill_nonneg p
  unfold bandFee
  split_ifs <;> positivity

theorem band_colength {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
      l ≤ D.bandFee p * finrank ℂ D.SourceForm ∧
      ColengthDvd D.integralSourceForms S (p ^ l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S, φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 (p ^ (D.thinAllowed p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  by_cases hN : p = D.N
  · rw [show D.bandFee p = D.levelFee p by simp only [bandFee,levelFee,ite_eq_left hN]]
    exact level_colength
  by_cases h_mem : p ∈ D.smallNonsplitPrimes
  · rw [bandFee,ite_eq_right hN,ite_eq_left h_mem]
    by_cases h_exc : D.IsExceptional p
    · obtain ⟨Λ,hΛ⟩ := D.exists_isFullMark
        (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem).1 h_exc
      obtain ⟨-,l,hl,h_index⟩ := hΛ.toIsMarked.band_colength
      refine ⟨l,_,hl,h_index,fun ϑ Ψ hΨ hQ φ hφ _ => ?_⟩
      rw [thinAllowed,ite_eq_left h_mem]
      exact hΨ.thin_composite hQ hΛ hφ
    have hb := D.bandBill_nonneg p
    simp only [thinAllowed,ite_eq_left h_mem]
    have h_nonsplit : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
    have h_paid : D.m * D.collisionSum p ∅ ≤ D.thinLoss p :=
      thin_collision h_nonsplit h_exc
    refine ⟨0, D.integralSourceForms, by rw [Nat.cast_zero]; positivity, .of_le le_rfl,
      fun ϑ Ψ hΨ hQ φ hφ _ ↦ ?_⟩
    obtain ⟨Ψ', hΨ', h_eq⟩ : ∃ Ψ' : D.Translations →₀ ℂ, IsWeakChainDatum ϑ Ψ' ∧
        ∀ φ : D.SourceForm, compositeLift ϑ Ψ φ = restrictedChain ϑ Ψ' φ :=
      hΨ.exists_isWeakChainDatum_compositeLift_eq
    rw [h_eq]
    exact (hΨ'.thin_restricted hQ hφ h_nonsplit).rpow_mono (by linarith)

  rw [show D.bandFee p = D.levelFee p by
    simp only [bandFee,levelFee,indexFee,ite_eq_right hN,ite_eq_right h_mem]]
  exact level_colength

end New.Data
end
end

section
noncomputable section
namespace New.Data
open Real Finset Module
open scoped Classical
variable {P : Parameters} (D : Data P)

lemma band_small (U : Finset ℕ) (hu : U ⊆ D.smallNonsplitPrimes) :
    ∑ p ∈ U, D.bandBill p * log p ≤ 9 := by
  have h (p : ℕ) (hp : p ∈ U) : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
    simpa [Nat.lt_ceil] using hu hp
  have hp : 0 < D.m := by linarith only [D.ten_thousand_le_m]
  have hm : (0:ℝ) < D.m := by exact_mod_cast hp
  have h₁ := AegisOmega.Band.prime_cutoff U (fun p hp => (h p hp).2.1) D.m hp
  have hlog : Real.log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (Real.log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (Real.exp_nonneg _))
  have h₂ : ∑ p ∈ U, log p / p ≤ 2 * D.logX₁ := by
    refine le_trans ?_ ((sum_vonMangoldt_div_le ⌊D.x₁⌋₊).trans (by gcongr))
    calc
      _ = ∑ p ∈ U, ArithmeticFunction.vonMangoldt p / p := by
        refine sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (h p hp).2.1]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        exact mem_Ioc.mpr ⟨(h p hp).2.1.pos,Nat.le_floor (h p hp).1.le⟩
  have h₃ : 5 / (D.m:ℝ) * (2 * D.logX₁) ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [(D.le_of_hasLogBound : 20 * D.logX₁ ≤ D.m)]
  calc
    _ = 3 * (∑ p ∈ U, D.m / (max (D.m:ℝ) p)^2 * log p) +
        5/(D.m:ℝ) * (∑ p ∈ U, log p / p) := by
      rw [mul_sum, mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      unfold bandBill
      ring
    _ ≤ 3 * (2*log 4) + 1/2 := add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₃)
    _ ≤ _ := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
      norm_num
      linarith only [Real.log_two_lt_d9]

theorem band_exact (U : Finset ℕ) :
    ∑ p ∈ U, D.bandFee p * log p ≤ (D.f:ℝ) * D.a + 9 * (#D.aPlaces:ℝ) * D.a := by
  let K : ℝ := D.f * D.a
  let J : ℝ := #D.aPlaces * D.a
  have hN : 0 < log D.N := HasLogBound.pos D
  have ht (p : ℕ) : D.bandFee p * log p ≤
      (if p = D.N then K else 0) +
      J * (if p ∈ D.smallNonsplitPrimes then D.bandBill p * log p else 0) := by
    by_cases he : p = D.N
    · rw [he, bandFee, ite_eq_left rfl,div_mul_cancel₀ _ hN.ne',ite_eq_left rfl]
      have hb := D.bandBill_nonneg D.N
      have hn := hN.le
      unfold J K
      apply le_add_of_nonneg_right
      split <;> positivity
    · rw [bandFee,ite_eq_right he,ite_eq_right he,zero_add]
      unfold J
      split <;> exact le_of_eq (by ring)
  refine (sum_le_sum (fun p _ => ht p)).trans ?_
  rw [sum_add_distrib,sum_ite_eq',← mul_sum,sum_ite_mem]
  have hk : (if D.N ∈ U then K else 0) ≤ K := by
    unfold K
    split
    · exact le_rfl
    · positivity
  have hj : 0 ≤ J := by unfold J; positivity
  exact (add_le_add hk (mul_le_mul_of_nonneg_left
    (D.band_small (U ∩ D.smallNonsplitPrimes) inter_subset_right) hj)).trans_eq (by
      unfold K J
      ring)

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

lemma bill (U : Finset ℕ) : ∑ p ∈ U, D.bandFee p * log p ≤ 10 * (D.f * D.a) := by
  have ha : #D.aPlaces ≤ D.f := by
    rw [D.f_eq_card_aPlaces_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (NeZero.pos P.q₀))
  have hb : (#D.aPlaces:ℝ) ≤ D.f := by exact_mod_cast ha
  linarith only [D.band_exact U,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) D.a)]

lemma one_index (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.SourceForm * (10 * (D.f * D.a))) := by
  -- This time the cost is tracked against the full source dimension.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.bandFee l)
    (fun l ↦ mul_nonneg (by positivity) (D.bandFee_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · simp only [mul_assoc _ (D.bandFee _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left (bill D U) (by positivity)
  let : PadicPlace ι.1 := ι.place
  obtain ⟨j,S,hj,h_index,h_gauge⟩ :=
    band_colength (D:=D) (p:=ι.1)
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

theorem family_index (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.squarePoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.SourceForm * (10 * (D.f * D.a))) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ n z ↦ one_index D s) hy

end AegisOmega.Band
end
end
