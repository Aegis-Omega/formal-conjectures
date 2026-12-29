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
src/New/UpperBound/Size/ShortColumns.lean (short source and ramified source forms).
Copyright 2026 Anthropic, PBC.

Changes: pay the logarithm of the short basis constant at the smaller
scale f a (log b)^(7/6), including the factor 4^f for ramification. The local
integrality requirement in New.IsShort is unchanged.
-/

noncomputable section
namespace New
open NumberField Matrix Finset Fintype Submodule Space Rows Norms.L2Operator MvPolynomial
namespace Data
open Representation Module Valued Subgroup

/-- Reserve the cost of all ramifying operators before constructing the short forms. -/
lemma span_isSquareShort_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.SourceForm | IsShort (D.squareUnit.exp / 4 ^ D.f) φ.val} = ⊤ := by
  have h_boxes : boxes D.columnCount (Fintype.card (D.X 0)) ≤ D.f * D.a := by
    simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦ D.sum_height_mul_columnCount_le τ
  -- The base in `h_bound` is `shortBasisConst` for the rank `D.k` of `X_0` and the natural number
  -- `D.q₁ * P.d`, which lies in the different of `E`; `D.squareUnit` bounds its logarithm.
  have h_const : (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) =
      6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 := by
    simp [n]
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.squareUnit.exp := by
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
lemma span_isSquareShort_ramifiedSourceForms_eq_top {P : Parameters} (D : Data P) :
    span ℂ {φ : D.ramifiedSourceForms | IsShort D.squareUnit.exp (φ : D.SourceForm).val} = ⊤ := by
  -- The `Z`-short source forms span, and `∏ (1 - z_w)` makes them `4 ^ f Z`-short.
  let Z : ℝ := D.squareUnit.exp / 4 ^ D.f
  have h_maps : Set.MapsTo (D.ramifyingOp univ) {φ : D.SourceForm | IsShort Z φ.val}
      {φ : D.SourceForm | IsShort D.squareUnit.exp φ.val} := by
    intro φ hφ
    simpa [Z, card_piNPlaces, mul_div_cancel₀] using D.isShort_ramifyingOp univ hφ
  exact span_setOf_mem_eq_top_of_eq_range D.ramifiedSourceForms_eq_range D.span_isSquareShort_eq_top
    h_maps

#print axioms span_isSquareShort_eq_top
#print axioms span_isSquareShort_ramifiedSourceForms_eq_top

end Data
end New
end
