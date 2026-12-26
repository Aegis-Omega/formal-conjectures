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

import New.Spanning.MainTerm.EnergyEstimate
import New.Spanning.RemainingTerms.Sum

/-! Local test, not upstream: the consumers of `IsAdmissible.mul_identitySecondMoment_le`
(threshold `b^(11kf)`) re-proved from the hypothesis `h9 : b^(9kf) 𝒟_id ≤ 𝒟_main` in its place.
Every other use of `IsAdmissible` is unchanged. Statements marked "same" are the original
statements verbatim; the two intermediate lemmas carry the weaker exponent. -/

section MainTermEstimate
open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex
namespace New.Filling
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

/-- Same statement as `sieve_constant_le` (EnergyEstimate.lean:273), proved from `h9`. -/
lemma sieve_constant_le_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment) {kPred numSieved : ℕ} (hk : 𝔰.k = kPred + 1)
    (h_numSieved : numSieved ≤ Core.numInfPlaces E) :
    (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        ((∏ i ∈ Finset.range 𝔰.n, S.poissonConst i) *
          ((∏ v : NumberField.InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
              ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved) +
            S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.decayConst)) ≤
      S.normalizingConst kPred ^ 2 *
        ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment *
          S.unipotentCovolume ^ 2) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_cell : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  rw [prod_poissonConst_eq hk]
  set f : ℕ := Core.numInfPlaces E
  set r : ℝ := S.normalizingConst kPred
  set w : ℝ := volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 / 𝔰.openCellConst ^ f
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment * S.unipotentCovolume ^ 2
  -- The masses: the constants make up the main second moment.
  have h_const : S.scaledSiegelConst * w ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * S.unipotentCovolume ^ 2 := by
    have h_scale : 0 < S.frameScaleProd :=
      prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _
    grw [IsAdmissible.scaledSiegelConst_le]
    refine le_of_eq ?_
    simp only [w, f]
    field_simp [volÔ_ne_zero (E := E)]
  have h_mass : S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
      ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) ≤
        (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) * y := by
    grw [prod_div_distrib, prod_const, card_univ, ← besselDegree, h_const,
      one_add_inv_pow_ten_pow_le]
    refine le_of_eq ?_
    simp only [y, inv_pow (S.b ^ (6 * 𝔰.k))]
    field_simp
  -- The errors: they are at most `b ^ (O(n⁹ f))` times `dim` times the identity second moment,
  -- which is at most `b ^ (-11 𝔰.k f)` times the main second moment.
  have h_error : S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst) ≤
      S.b⁻¹ ^ 10 * y := by
    have h_exp : 2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved) ≤
        9 * (𝔰.k * f) := by
      have h_rank : 512000 * 𝔰.n ^ 9 ≤ 𝔰.k := S.pow_le_k.trans_eq' (by ring)
      linarith [Nat.mul_le_mul_right f h_rank, Nat.mul_le_mul_left 𝔰.k h_numSieved,
        show 0 < 𝔰.n ^ 9 * f from Nat.mul_pos (by positivity) Fintype.card_pos]
    calc
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.scaledSiegelConst * w * S.decayConst) := by ring
      _ ≤ S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.b ^ (𝔰.n ^ 9 * f) *
          (S.b ^ (2 * 𝔰.k * f) * S.identitySecondMoment * S.unipotentCovolume ^ 2)) := by
        grw [scaledSiegelConst_mul_decayConst_le, IsAdmissible.card_besselCoord_le]
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved)) *
          S.identitySecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        simp only [pow_add, inv_pow, ← pow_mul]
        field_simp
      _ ≤ S.mainSecondMoment *
          (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
        grw [h_exp, h9]
      _ = _ := by ring
  calc
    _ = r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        (S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) +
        S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.decayConst))) := by ring
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) + S.b⁻¹ ^ 10) * y) := by
      grw [h_mass, h_error]
      exact le_of_eq (by ring)
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 4) * y) := by
      grw [one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four (by positivity)
        (by simpa using inv_anti₀ (by simp) S.thousand_le_b)]
    _ = _ := by ring

end New.Filling
end MainTermEstimate

namespace New
open Matrix Complex Module InnerProductSpace EuclideanSpace Finset Fintype
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
namespace Filling

/-- MomentBounds.lean:113 with exponent `9 - 6 = 3` in place of `11 - 6 = 5`. -/
lemma pow_mul_identitySecondMoment_le_mul_mainSecondMoment_of_nine [hS : S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment)
    (places : Finset (S.chosenPlaces 0)) :
    S.b ^ (3 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_places : #places ≤ Core.numInfPlaces E :=
    places.card_le_univ.trans_eq (S.card_chosenPlaces 0)
  rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (S.b ^ (6 * 𝔰.k)) ^ Core.numInfPlaces E *
        (S.b ^ (3 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment) := by
        gcongr
        exact one_le_pow₀ hb
    _ = S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by ring
    _ ≤ S.mainSecondMoment := h9

/-- Same statement as `eight_mul_M_pow_mul_identitySecondMoment_le` (MomentBounds.lean:164);
needs `23 f + 1 ≤ 3 k f` in place of `≤ 5 k f`. -/
lemma eight_mul_M_pow_mul_identitySecondMoment_le_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment) :
    8 * S.M ^ Core.numInfPlaces E * S.identitySecondMoment ≤
      (S.b ^ (6 * 𝔰.k))⁻¹ ^ #(univ : Finset (S.chosenPlaces 0)) * S.mainSecondMoment := by
  have h_id_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_exp : 23 * Core.numInfPlaces E + 1 ≤ 3 * (𝔰.k * Core.numInfPlaces E) := by
    nlinarith [S.thousand_mul_le_k, NeZero.one_le (n := Core.numInfPlaces E)]
  have hb : 1000 ≤ S.b := S.thousand_le_b
  calc _ ≤ S.b * (S.b ^ 23) ^ Core.numInfPlaces E * S.identitySecondMoment := by
        grw [M_le_b_pow, show (8 : ℝ) ≤ S.b by linarith]
    _ ≤ S.b ^ (3 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment := by
      grw [← pow_mul, ← pow_succ', pow_le_pow_right₀ S.one_le_b h_exp]
    _ ≤ _ := pow_mul_identitySecondMoment_le_mul_mainSecondMoment_of_nine h9 univ

/-- The fact `h_id` used by `secondMoment_fixer_isOpenElement_le` (MomentBounds.lean:274-275),
same statement, from `h9`. -/
lemma identitySecondMoment_le_target_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment)
    (places : Finset (S.chosenPlaces 0)) :
    S.identitySecondMoment ≤ (S.b ^ (6 * 𝔰.k))⁻¹ ^ #places * S.mainSecondMoment :=
  (le_mul_of_one_le_left identitySecondMoment_nonneg (one_le_pow₀ S.one_le_b)).trans
    (pow_mul_identitySecondMoment_le_mul_mainSecondMoment_of_nine h9 places)

/-- Terms.lean:504 with `τ ^ 36 = b ^ (9 k f)` in place of `τ ^ 44`. -/
lemma tailScale_pow_mul_identitySecondMoment_le_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) *
      S.identitySecondMoment ≤ S.mainSecondMoment) :
    S.tailScale ^ 36 * S.identitySecondMoment ≤ S.mainSecondMoment := by
  rw [pow_mul _ 4 9, tailScale_pow_four, ← pow_mul']
  exact h9

/-- Same statement as `cellRankSecondMoment_le_mainSecondMoment` (Sum.lean:319), from `h9`. -/
lemma cellRankSecondMoment_le_mainSecondMoment_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment)
    (j : Fin (𝔰.ϱ + 2)) :
    S.cellRankSecondMoment j ≤ S.mainSecondMoment := by
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  unfold cellRankSecondMoment
  split_ifs
  · rfl
  · calc
      S.identitySecondMoment / S.tailScale ^ 16 ≤ S.identitySecondMoment :=
        div_le_self h_id (one_le_pow₀ hτ)
      _ ≤ S.tailScale ^ 36 * S.identitySecondMoment := le_mul_of_one_le_left h_id (one_le_pow₀ hτ)
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le_of_nine h9

/-- Same statement as `pairCountScale_le_mainSecondMoment` (OrbitSize.lean:102), from `h9`. -/
lemma pairCountScale_le_mainSecondMoment_of_nine [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment) :
    S.pairCountScale ≤ S.mainSecondMoment := by
  have : Nonempty 𝔰.κ := ⟨𝔰.k₀⟩
  grw [pairCountScale, ← tailScale_pow_mul_identitySecondMoment_le_of_nine h9, identitySecondMoment,
    sourceDim, ← S.N_prime.one_le, ← one_le_tailScale, ← NeZero.one_le (n := card S.BesselCoord)]
  simp

/-- Same statement as `div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment`
(SchurOrbit.lean:921), from `h9`; the top case needs `8 ≤ 36`. -/
lemma div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment_of_nine
    [S.IsAdmissible]
    (h9 : S.b ^ (9 * (𝔰.k * Core.numInfPlaces E)) * S.identitySecondMoment ≤ S.mainSecondMoment)
    {j : Fin (𝔰.ϱ + 2)} (hj : j ≠ 0) :
    S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment ≤
      S.cellRankSecondMoment j := by
  have hτ : 1 ≤ S.tailScale := one_le_two.trans two_le_tailScale
  have h_identityMoment_nonneg : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  unfold cellRankSecondMoment
  split_ifs with h_top
  · calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 * S.identitySecondMoment := by
          grw [div_le_self (by positivity) (by bound)]
      _ ≤ S.tailScale ^ 36 * S.identitySecondMoment := by
          gcongr
          lia
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le_of_nine h9
  · have h_min_ne : min 𝔰.ϱ j ≠ 0 := by
      rw [min_eq_right (not_lt.1 h_top)]
      exact Fin.val_ne_zero_iff.2 hj
    calc S.tailScale ^ 8 / (S.tailScale ^ 32) ^ min 𝔰.ϱ j * S.identitySecondMoment
        ≤ S.tailScale ^ 8 / S.tailScale ^ 32 * S.identitySecondMoment := by
          grw [← le_self_pow₀ (by bound) h_min_ne]
      _ = S.identitySecondMoment / S.tailScale ^ 24 := by field_simp
      _ ≤ S.identitySecondMoment / S.tailScale ^ 16 := by
          gcongr
          lia

end Filling
end New

-- Axiom report.
#print axioms New.Filling.sieve_constant_le_of_nine
#print axioms New.Filling.eight_mul_M_pow_mul_identitySecondMoment_le_of_nine
#print axioms New.Filling.identitySecondMoment_le_target_of_nine
#print axioms New.Filling.cellRankSecondMoment_le_mainSecondMoment_of_nine
#print axioms New.Filling.pairCountScale_le_mainSecondMoment_of_nine
#print axioms New.Filling.div_tailScale_pow_mul_identitySecondMoment_le_cellRankSecondMoment_of_nine
