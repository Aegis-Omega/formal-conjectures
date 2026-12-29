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

public import FormalConjecturesUtil.AegisQ20.AegisWeightedMomentV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Spread at a variable slope

The translate identity, passage to the preimage, and their Lean text are adapted
from Levent Alpöge's proof, readable edition by Anthropic, PBC (Apache-2.0),
72fead102f663d5c7a407964a13dc0cf9d977207,
New/Spanning/SecondMoment/FewTranslates.lean. The test is now a weighted sum
of two nested projections. The same group, target and moment are used.
-/

open Module LinearMap Finset
open scoped InnerProductSpace
noncomputable section

namespace AegisOmega.Weighted
open New

/-- A lower bound for the dimension gained modulo any subspace. -/
def Spreads {Θ V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (B : Θ → V →ₗ[ℂ] W) (r η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let α : ℝ := finrank ℂ F / finrank ℂ W
  ∃ s : Θ, finrank ℂ (F.comap (B s)) ≤
    (1 - r * (1 - α) + η) * finrank ℂ V

section
open Complex
variable {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {Γ : Type} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}
  {pr₀ : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}

theorem weighted_mean (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2))
    {W : Submodule ℂ T} (hw : W ≤ range pr₀)
    {α : ℝ} (ha : 0 ≤ α) (hdim : (finrank ℂ W : ℝ) = α * finrank ℂ (range pr₀))
    {b : ℝ} (hb : 1 ≤ b) :
    ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ *
        ((1 - (1 - 1 / (2 * b)) * (1 - α) + 3 / 2 * b * ε - ε) * finrank ℂ S) := by
  set sumBB : PiLp 2 fun _ : Fin (finrank ℂ T) ↦ T :=
    ∑ s : Γ, hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint)
  have h_norm : ‖sumBB‖ ^ 2 = Fintype.card Γ * ∑ s,
    hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul
      (fun s ↦ ((hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
        (inner_hilbertSchmidtVector_translate hρ B),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  let C := ((b - 1 : ℝ) : ℂ) • hilbertSchmidtVector (orthoProj (range pr₀)) +
    hilbertSchmidtVector (orthoProj W)
  have hq : finrank ℂ (range pr₀) * ‖sumBB‖ ^ 2 ≤
      (1 + ε) * ((Fintype.card Γ : ℝ) * finrank ℂ S) ^ 2 := by
    rw [h_norm]
    linarith only [mul_le_mul_of_nonneg_left h_moment (Nat.cast_nonneg (α := ℝ) (Fintype.card Γ))]
  have hc : re ⟪C, sumBB⟫_ℂ ≤
      (b - (1 - 1 / (2 * b)) * (1 - α) + b * ε / 2) *
        ((Fintype.card Γ : ℝ) * finrank ℂ S) :=
    (re_le_norm _).trans ((norm_inner_le_norm C sumBB).trans
      (weighted_young hb hε ha (by positivity) (nested_proj_norm hw hdim b) hq))
  have hi (U : Submodule ℂ T) :
      re ⟪hilbertSchmidtVector (orthoProj U), sumBB⟫_ℂ =
      ∑ s : Γ, hilbertSchmidtNorm (orthoProj U ∘ₗ ρ s ∘ₗ B) ^ 2 := by
    simp only [sumBB, hilbertSchmidtNorm_orthoProj_comp_sq, inner_sum, re_sum]
  unfold C at hc
  rw [inner_add_left, inner_smul_left, conj_ofReal, add_re, re_ofReal_mul, hi, hi] at hc
  have hl := mul_le_mul_of_nonneg_left (target_mass hρ hpr₀ h_comm h_isom)
    (sub_nonneg.mpr hb)
  linarith only [hc, hl]

theorem spreads_of_moment (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s))
    (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) {b : ℝ} (hb : 1 ≤ b) :
    Spreads (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
      (1 - 1 / (2 * b)) (3 / 2 * b * ε) := by
  intro W₀ α
  set W : Submodule ℂ T := W₀.map (range pr₀).subtype
  have hα : 0 ≤ α := by positivity
  have h_dim : (finrank ℂ W : ℝ) = α * finrank ℂ (range pr₀) := by
    rw [Submodule.finrank_map_subtype_eq]
    have h_zero (h : (finrank ℂ (range pr₀) : ℝ) = 0) : (finrank ℂ W₀ : ℝ) = 0 :=
      mod_cast Nat.eq_zero_of_le_zero (W₀.finrank_le.trans_eq (mod_cast h))
    exact (div_mul_cancel_of_imp h_zero).symm
  have h_mean := weighted_mean hρ hpr₀ h_comm hε h_isom h_moment
    (show W ≤ range pr₀ from Submodule.map_subtype_le _ W₀) hα h_dim hb
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        (1 - (1 - 1 / (2 * b)) * (1 - α) + 3 / 2 * b * ε - ε) * finrank ℂ S :=
    exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  -- On the preimage `W'` of `W` the maps `s pr₀ B` and `pr_W s B` agree.
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = orthoProj W (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ range pr₀ := Submodule.map_subtype_le _ W₀ hw
      simp [← hpr₀.isSymmetric _ y, ← End.mul_apply pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← End.mul_apply, ← (h_comm s).eq, End.mul_apply]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ≤ hilbertSchmidtNorm
    (orthoProj W ∘ₗ ρ s ∘ₗ B) := by
    refine (hilbertSchmidtNorm_le_of_norm_le fun x ↦ ?_).trans
      (hilbertSchmidtNorm_comp_orthoProj_le _ W')
    have h_isometry (y : T) : ‖ρ s y‖ = ‖y‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
    calc ‖pr₀ (B (orthoProj W' x))‖
        = ‖ρ s (pr₀ (B (orthoProj W' x)))‖ := (h_isometry _).symm
      _ ≤ ‖orthoProj W (ρ s (B (orthoProj W' x)))‖ := by
          rw [h_agree (orthoProj W' x) (W'.starProjection_apply_mem x)]
  have h_near : finrank ℂ W' - ε * finrank ℂ S ≤ hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ^
    2 :=
    h_isom W'
  linarith [pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h_preimage 2]

end
end AegisOmega.Weighted
