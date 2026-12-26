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

public import FormalConjecturesUtil.AegisQ20.New.Spanning.SecondMoment.FewTranslates

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A weighted test of the translate moment

Uses the second-moment identities of Levent Alpöge's proof, readable edition by
Anthropic, PBC, 72fead102f663d5c7a407964a13dc0cf9d977207, Apache-2.0.
Test the average Gram operator against P_W + (b - 1) P_U, W ≤ U. The known
mass on the entire target U pays for the second summand. In this way the
coefficient on the missing share rises from 1/2 to 1 - 1/(2b).
-/

open Module LinearMap Finset
open scoped InnerProductSpace
noncomputable section

namespace AegisOmega.Weighted
open New

/-- Scalar form of Cauchy–Schwarz followed by weighted Young. -/
theorem weighted_young {b ε α d t u v : ℝ} (hb : 1 ≤ b) (hε : 0 ≤ ε)
    (hα : 0 ≤ α) (hd : 0 ≤ d)
    (hu : u ^ 2 = ((2 * b - 1) * α + (b - 1) ^ 2) * t)
    (hv : t * v ^ 2 ≤ (1 + ε) * d ^ 2) :
    u * v ≤ (b - (1 - 1 / (2 * b)) * (1 - α) + b * ε / 2) * d := by
  have bp : 0 < b := zero_lt_one.trans_le hb
  let K := (2 * b - 1) * α + (b - 1) ^ 2
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (by linarith) hα) (sq_nonneg _)
  have he : b - (1 - 1 / (2 * b)) * (1 - α) + b * ε / 2 =
      (K + b ^ 2 * (1 + ε)) / (2 * b) := by
    unfold K
    field_simp
    ring
  rw [he]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, hu, mul_assoc, mul_pow]
  refine (mul_le_mul_of_nonneg_left hv hK).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg d)
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (K - b ^ 2 * (1 + ε))]

variable {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

theorem nested_proj_norm {W U : Submodule ℂ T} (hw : W ≤ U)
    {α : ℝ} (hα : (finrank ℂ W : ℝ) = α * finrank ℂ U) (b : ℝ) :
    ‖((b - 1 : ℝ) : ℂ) • hilbertSchmidtVector (orthoProj U) +
      hilbertSchmidtVector (orthoProj W)‖ ^ 2 =
      ((2 * b - 1) * α + (b - 1) ^ 2) * finrank ℂ U := by
  have he : orthoProj U ∘ₗ orthoProj W = orthoProj W :=
    LinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.2 (hw (W.starProjection_apply_mem x))
  have hi : ⟪hilbertSchmidtVector (orthoProj U), hilbertSchmidtVector (orthoProj W)⟫_ℂ =
      ((finrank ℂ W : ℝ) : ℂ) := by
    rw [inner_hilbertSchmidtVector, adjoint_orthoProj, he,
      ← hilbertSchmidtNorm_orthoProj_sq, hilbertSchmidtNorm_sq_eq_trace,
      adjoint_orthoProj, orthoProj_comp_self]
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, Complex.conj_ofReal, hi,
    ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change _ * hilbertSchmidtNorm (orthoProj U) ^ 2 + _ +
    hilbertSchmidtNorm (orthoProj W) ^ 2 = _
  rw [hilbertSchmidtNorm_orthoProj_sq, hilbertSchmidtNorm_orthoProj_sq, hα]
  ring

variable {Γ : Type} [Group Γ] [Fintype Γ] {ρ : Representation ℂ Γ T}
  {pr : T →ₗ[ℂ] T} {B : S →ₗ[ℂ] T} {ε : ℝ}

theorem target_mass (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hpr : pr.IsSymmetricProjection) (hc : ∀ s : Γ, Commute pr (ρ s))
    (hiso : IsNearIsometry (pr ∘ₗ B) ε) :
    (1 - ε) * ((Fintype.card Γ : ℝ) * finrank ℂ S) ≤
      ∑ s : Γ, hilbertSchmidtNorm (orthoProj (range pr) ∘ₗ ρ s ∘ₗ B) ^ 2 := by
  have he : orthoProj (range pr) = pr := by
    obtain ⟨_, h⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hpr
    exact h.symm
  have ht : orthoProj (⊤ : Submodule ℂ S) = LinearMap.id := by
    ext1 x
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_top)
  have hi := hiso ⊤
  rw [ht, comp_id, finrank_top] at hi
  rw [he, mul_left_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun s _ => ?_
  rw [sub_mul, one_mul]
  refine hi.trans (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) ?_ 2)
  refine hilbertSchmidtNorm_le_of_norm_le fun x => ?_
  have hu (y : T) : ‖ρ s y‖ = ‖y‖ := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
  change ‖pr (B x)‖ ≤ ‖pr (ρ s (B x))‖
  rw [← End.mul_apply, (hc s).eq, End.mul_apply, hu]

end AegisOmega.Weighted
