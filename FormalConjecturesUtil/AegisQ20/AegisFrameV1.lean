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

public import FormalConjecturesUtil.AegisQ20.AegisPriceV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# The dimension used in the geometric estimate

Extract exactly the rank of the selected images, then compare before
discarding the missing directions. The choice of spanning set is based on
the construction in Levent Alpöge's proof, Anthropic readable edition,
`New/Reduction/MainInequality.lean`. No theorem in that file is imported.
-/

namespace AegisOmega.Discrete.Lift
open Finset Module Submodule Real
noncomputable section

/-- A spanning set gives an independent family of images of the exact rank.
The witnesses use the same finite set `t` that pays the index. -/
theorem pick_images {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : I → V →ₗ[ℂ] W) (t : Finset I) {s : Set V} (hs : span ℂ s = ⊤) :
    ∃ (n : ℕ) (u : Fin n → W),
      n = finrank ℂ ↥(⨆ i ∈ t, (f i).range) ∧
      LinearIndependent ℂ u ∧ (n:ℝ) ≤ finrank ℂ W ∧
      ∀ j, ∃ i ∈ t, ∃ v ∈ s, f i v = u j := by
  let B := ⋃ i ∈ t, f i '' s
  have e : span ℂ B = ⨆ i ∈ t, (f i).range := by
    simp only [B, span_iUnion₂, span_image, hs, Submodule.map_top]
  obtain ⟨u,hmem,_,hu⟩ := exists_fun_fin_finrank_span_eq ℂ B
  refine ⟨finrank ℂ (span ℂ B), u, ?_, hu, ?_, ?_⟩
  · rw [e]
  · exact_mod_cast (show finrank ℂ (span ℂ B) ≤ finrank ℂ W by
      simpa using hu.fintype_card_le_finrank)
  intro j
  simpa only [B, Set.mem_iUnion, exists_prop, Set.mem_image] using hmem j

/-- The exact-rank estimate for a family of linear maps. The hypothesis
`hvol` is used once, on the selected independent short images. -/
theorem frame_cost {V W I : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : I → V →ₗ[ℂ] W) (t : Finset I) {s : Set V} (hs : span ℂ s = ⊤)
    {m R A L U r τ : ℝ}
    (hτ : 0 < τ) (hf : τ ≤ finrank ℂ ↥(⨆ i ∈ t, (f i).range))
    (hU : 0 ≤ U) (hL : 40 ≤ L) (hc : 44*(U*L) ≤ A)
    (hi : r ≤ 5*(finrank ℂ W:ℝ)*log (1+2*exp L ^ 2))
    (hvol : ∀ {n : ℕ} {u : Fin n → W}, LinearIndependent ℂ u → τ ≤ n →
      (∀ j, ∃ i ∈ t, ∃ v ∈ s, f i v = u j) →
      (finrank ℂ W:ℝ)*(A-3*(U*L)) ≤ (n:ℝ)*(A-m*R+U*L) + 2*(r*(2*U))) :
    let n : ℝ := finrank ℂ ↥(⨆ i ∈ t, (f i).range)
    let N : ℝ := finrank ℂ W
    n*(m*R) + (N-n)*(A+U*L) ≤ N*charge U L ∧
    m*R ≤ charge U L ∧ m*R ≤ 45*(U*L) := by
  obtain ⟨n,u,he,hu,hn,hm⟩ := pick_images f t hs
  rw [← he] at hf
  simp only [← he]
  exact fourth_law (hτ.trans_le hf) hn hU hL hc hi (hvol hu hf hm)

#print axioms frame_cost

end
end AegisOmega.Discrete.Lift
