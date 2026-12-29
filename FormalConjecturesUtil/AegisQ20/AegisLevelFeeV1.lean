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

public import FormalConjecturesUtil.AegisQ20.AegisThinLiftV1
public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeError

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The logarithmically weighted level fee

Adapted from Levent Alpöge's proof, readable edition by Anthropic, PBC.
Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/UpperBound/Divisibility/{ColengthAtLevel,LocalDivisibility}.lean
and grh/src/New/Reduction/PrimeSums.lean.

Retain the mean degree until the level logarithm has been paid. Away from
the level use the existing thin colength and sum over small primes with
the von Mangoldt weight. The gauge estimate is unchanged.
-/

noncomputable section
open Module Finset Submodule Real
namespace New.Data

section Fees
variable {P : Parameters} (D : Data P)

def levelFee (p : ℕ) : ℝ :=
  if p = D.N then D.f * D.a / Real.log D.N else D.indexFee p

lemma levelFee_nonneg (p : ℕ) : 0 ≤ D.levelFee p := by
  have hN : 0 < Real.log D.N := HasLogBound.pos D
  unfold levelFee
  split
  · positivity
  · exact D.indexFee_nonneg p

lemma levelFee_sum (U : Finset ℕ) :
    ∑ p ∈ U, D.levelFee p * Real.log p ≤
      31 * (D.f * D.a) * (D.logX₁ + Real.exp 1000) := by
  let I := Ioc 0 ⌊D.x₁⌋₊
  let K : ℝ := D.f * D.a
  let C (p : ℕ) : ℝ := 15 * K * (ArithmeticFunction.vonMangoldt p / p)
  have hK : 0 ≤ K := by unfold K; positivity
  have hC (p : ℕ) : 0 ≤ C p := by unfold C; positivity
  have hN : 0 < Real.log D.N := HasLogBound.pos D
  have hpt (p : ℕ) : D.levelFee p * Real.log p ≤
      (if p ∈ I then C p else 0) + if p = D.N then K else 0 := by
    have hsmall : 0 ≤ if p ∈ I then C p else 0 := by split <;> first | exact hC p | exact le_rfl
    by_cases he : p = D.N
    · rw [levelFee, ite_eq_left he, ite_eq_left he]
      apply le_add_of_nonneg_of_le hsmall
      rw [he, div_mul_cancel₀ _ hN.ne']
    rw [levelFee, ite_eq_right he, ite_eq_right he, add_zero, indexFee, ite_eq_right he]
    by_cases hp : p ∈ D.smallNonsplitPrimes
    · obtain ⟨hpx, hprime, -⟩ : p < D.x₁ ∧ p.Prime ∧ chiK P.d p ≠ 1 := by
        simpa [Nat.lt_ceil] using hp
      have hi : p ∈ I := mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor hpx.le⟩
      rw [ite_eq_left hp, ite_eq_left hi]
      unfold C K
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      exact le_of_eq (by ring)
    rw [ite_eq_right hp, zero_mul]
    exact hsmall
  have hlog : Real.log ⌊D.x₁⌋₊ ≤ D.logX₁ :=
    (Real.log_le_iff_le_exp (mod_cast Nat.floor_pos.2 (D.le_of_hasLogBound : 1 ≤ D.x₁))).2
      (Nat.floor_le (Real.exp_nonneg _))
  have hscale : D.logX₁ ≤ D.logX₁ + Real.exp 1000 :=
    le_add_of_nonneg_right (Real.exp_pos _).le
  calc
    _ ≤ ∑ p ∈ U, ((if p ∈ I then C p else 0) + if p = D.N then K else 0) :=
      sum_le_sum fun p _ => hpt p
    _ = (∑ p ∈ U ∩ I, C p) + if D.N ∈ U then K else 0 := by
      rw [sum_add_distrib, sum_ite_mem, sum_ite_eq']
    _ ≤ (∑ p ∈ I, C p) + K := by
      refine add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => hC p)) ?_
      split <;> first | exact le_rfl | exact hK
    _ ≤ 15 * K * (2 * D.logX₁) + K := by
      unfold C I
      grw [← mul_sum, sum_vonMangoldt_div_le, hlog]
    _ ≤ 31 * K * D.logX₁ := by
      have hX : 1 ≤ D.logX₁ := le_trans (by norm_num : (1:ℝ) ≤ 1000) D.large_scales.1
      nlinarith only [mul_le_mul_of_nonneg_left hX hK]
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

end Fees

theorem level_colength {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p] :
    ∃ (l : ℕ) (S : Submodule embValRing D.SourceForm),
      l ≤ D.levelFee p * finrank ℂ D.SourceForm ∧
      ColengthDvd D.integralSourceForms S (p ^ l) ∧
      ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ → p.Coprime ϑ.normQ →
        ∀ φ ∈ S, φ ∈ D.ramifiedSourceForms →
          GaugeLe 1 (p ^ (D.thinAllowed p - D.gain p)) (compositeLift ϑ Ψ φ) := by
  by_cases he : p = D.N
  · subst p
    have hN : 0 < Real.log D.N := HasLogBound.pos D
    have hlarge : D.x₁ ≤ D.N := D.le_of_hasLogBound
    have hmem : D.N ∉ D.smallNonsplitPrimes := fun h =>
      (not_lt_of_ge hlarge) (mem_smallNonsplitPrimes_iff_isSmallNonsplit.mp h).1
    let l := D.sumDegreeOf (.inr ())
    have hindex : ColengthDvd (integralFormsAt D.SourceForm 1) D.upIntegralForms
        (D.N ^ (l * (D.ϱ + 1 + 1))) := D.colengthDvd_comap_upOperator_pow (D.ϱ + 1)
    refine ⟨l * (D.ϱ + 1 + 1),
      D.upIntegralForms.comap (D.SourceForm.subtype.restrictScalars embValRing),
      ?_, hindex.comap _ le_rfl fun _ _ ↦ mem_comap.2, fun ϑ Ψ hΨ _ φ hφ hram ↦ ?_⟩
    · have hl : (D.k * l : ℝ) ≤ finrank ℂ D.SourceForm * (D.f * D.a) :=
        mod_cast D.mul_sumDegreeOf_le (.inr ())
      have hs : (D.ϱ + 1 + 1 : ℝ) * D.a ≤ (D.a : ℝ) * D.k / Real.log D.N :=
        (le_div_iff₀ hN).2 D.le_of_hasLogBound
      rw [levelFee, ite_eq_left rfl]
      refine le_of_mul_le_mul_left (a := (D.k : ℝ)) ?_ (by simp)
      push_cast
      calc
        _ ≤ finrank ℂ D.SourceForm * (D.f * D.a) * (D.ϱ + 1 + 1 : ℝ) := by
          grw [← mul_assoc, hl]
        _ = finrank ℂ D.SourceForm * D.f * ((D.ϱ + 1 + 1 : ℝ) * D.a) := by ring
        _ ≤ finrank ℂ D.SourceForm * D.f * ((D.a : ℝ) * D.k / Real.log D.N) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
        _ = _ := by ring
    · rw [thinAllowed, ite_eq_right hmem, ite_eq_left rfl, D.gain_eq_zero (.inr hlarge), sub_zero]
      exact D.gaugeLe_compositeLift_at_N hΨ hram hφ
  rw [levelFee, ite_eq_right he]
  exact thin_colength

#print axioms levelFee_nonneg
#print axioms levelFee_sum
#print axioms level_colength
end New.Data
end
