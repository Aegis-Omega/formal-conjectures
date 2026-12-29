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
src/New/OneLift/HeckeValues/AlgebraicPartSize.lean (heightLe_norm_trivialLift_sq).
Copyright 2026 Anthropic, PBC.

We bound the conjugates of the multiplier directly at the smaller scale
f a (log b)² / (m k). The integrality argument at finite places is unchanged.
-/

noncomputable section
namespace New.Data
open Fintype Real WeilData CriticalPair AutChar
variable {P : Parameters} {D : Data P}

/-- The untwisted squared norm costs one square budget minus the jet sizes. -/
lemma heightLe_norm_trivialLift_sq_square {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (D.squareBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) fun _ : PrimePadicIso ↦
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
  have h_conj (σ : Gal(ℂ/P.K)) : log ‖σ mult‖ ≤ D.squareBudget - ∑ τ,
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
    have h_budget : D.x ^ 33 + 8 * D.f ≤ D.squareBudget := D.le_of_hasLogBound
    linarith [hr₀_le h_flat]
  -- The multiplier takes the whole bound at infinity, and nothing is lost at the primes.
  refine .of_mul_le (H := mult) (α := D.squareBudget - ∑ τ, D.jetSize (D.weight τ)) (e := 0)
    (by simp [mult, normSqP]) (fun σ ↦ ?_) (fun ι ↦ ?_) (by simp)
  · -- `σ` has the same moduli as some `σ'` fixing `K`
    obtain ⟨σ', hσ'⟩ := P.exists_algEquiv_norm_eq σ
    exact (hσ' mult).trans_le (le_exp_of_log_le (h_conj σ'))
  · -- `integralAlgebraicPart` at the trivial character is integral at every prime
    have h_prod : mult * normSqP = q.integralAlgebraicPart h_flat.2 .one :=
      div_mul_cancel₀ _ (by simp [normSqP])
    change ‖ι.2 (mult * normSqP)‖ ≤ exp 0
    simp [h_prod, norm_integralAlgebraicPart_one_le_one]

#print axioms heightLe_norm_trivialLift_sq_square
end New.Data
end
