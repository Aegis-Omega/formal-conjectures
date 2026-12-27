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
Uses Q17 (`2a1031fa`, `AegisSampleGapV1`, here `AegisGapInputV1`) and `AegisMeshV1`.
Drive patch `AEGIS-TwistEdge-2712`; local replay in research/rh/aegis_math/HANDOFF.md §5
(TWIST-EDGE-01, TWIST-EDGE-02).
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisCrestV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


/-- For one modulus and one auxiliary prime. This proof does not use
SampleInput or any existence theorem for an auxiliary prime or a zero. -/
theorem three_cases {q : ℕ} [NeZero q] (hd : d ≠ 2) (hcop : q.Coprime d)
    {β : ℝ} (hb : 1/2 ≤ β) (hu : β ≤ 1) :
    MatchedAbove d q β ∨
    (∀ C : ℝ, 0 ≤ C → ∃ᶠ n : ℕ in atTop, High d q β C n) ∨
    ∃ x : ℝ, β < x ∧ x < 1 ∧ MatchedAbove d q x ∧
      countZeros q x < orderSum d q x ∧ 4*density q < charge d q x ∧
      Mass (profile (negative d q) x) (charge d q x) ∧
      ∀ Δ : ℝ, 0 < Δ → ∀ᶠ X : ℝ in atTop, Deep d q x X Δ := by
  by_cases hh : MatchedAbove d q β
  · exact Or.inl hh
  right
  by_cases hc : Cap (volume d q) β
  · exact Or.inr (excess_of_cap hd hcop hb hc hh)
  exact Or.inl (positive_runs d q (by linarith) hu hc)

/-- No limit over exponents is required to use the signed test. -/
theorem one_mesh {q : ℕ} [NeZero q] (hd : d ≠ 2) (hcop : q.Coprime d)
    {β : ℝ} (hb : 1/2 ≤ β) (hc : Corners (volume d q) β)
    (hn : ∀ x : ℝ, β < x → x < 1 → countZeros q x < orderSum d q x →
      ∃ Δ : ℝ, 0 < Δ ∧ ∃ᶠ X : ℝ in atTop, ¬Deep d q x X Δ) :
    MatchedAbove d q β := by
  by_contra h
  obtain ⟨x,hx,h₁,_,ho,_,_,hp⟩ := excess_of_cap hd hcop hb (cap_of_corners hb hc) h
  obtain ⟨δ,hδ,he⟩ := hn x hx h₁ ho
  obtain ⟨_,hno,hy⟩ := (he.and_eventually (hp δ hδ)).exists
  exact hno hy

#print axioms three_cases
#print axioms one_mesh
end AegisOmega.TwistEdge
