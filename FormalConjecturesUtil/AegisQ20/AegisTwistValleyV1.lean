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

public import FormalConjecturesUtil.AegisQ20.AegisPlateauV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


def Deep (d q : ℕ) [Fact d.Prime] [NeZero q] (x X Δ : ℝ) :=
  ∃ n : ℕ, X < n ∧ ∀ k : ℕ, (k:ℝ) ≤ (n:ℝ)^((1+x)/2) →
    ((n+k:ℕ):ℝ) < X^(1+Δ) ∧
    volume d q (n+k) < -(density q/4 * ((n+k:ℕ):ℝ)^x)

theorem spread {q : ℕ} [NeZero q] {x β : ℝ}
    (hx : 0 < x) (hu : x < 1) (hb : 0 ≤ β) (hβ : β < x)
    (hc : Cap (volume d q) β)
    (hh : ∀ Δ : ℝ, 0 < Δ → ∀ᶠ X : ℝ in atTop, ∃ n : ℕ,
      X < n ∧ (n:ℝ) < X^(1+Δ) ∧ volume d q n < -(7/2 * density q * (n:ℝ)^x))
    (Δ : ℝ) (hΔ : 0 < Δ) :
    ∀ᶠ X : ℝ in atTop, Deep d q x X Δ := by
  have he := small_at_right hc hb hβ (half_pos (density_pos q))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp he
  filter_upwards [hh _ (half_pos hΔ),widen hΔ,eventually_gt_atTop (n₀:ℝ)] with X h hw ht
  obtain ⟨n,h₁,h₂,h₃⟩ := h
  have hn : n₀ < n := by exact_mod_cast ht.trans h₁
  have hn' : 0 < n := by omega
  refine ⟨n,h₁,fun k hk => ⟨?_,floor_valley d q hn' hx hu h₃ (hn₀ n hn.le) hk⟩⟩
  have hkn := (radius hn' hu.le hk).1
  have ht' : ((n+k:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show n+k ≤ 2*n by omega)
  exact (ht'.trans_lt (mul_lt_mul_of_pos_left h₂ zero_lt_two)).trans_le hw

/-- Q17 forces an entire stretch of the original arithmetic sequence to
be negative at the exponent of the rightmost real twist zero. -/
theorem valleys_of_twist (h : SampleInput) (hd : d % 18480 = 9239)
    {ψ : DirichletCharacter ℂ 18480} {ρ : ℂ}
    (hρ : entireL (quadTwist ψ d) ρ = 0) (hhalf : 1/2 < ρ.re) :
    ∃ x : ℝ, ρ.re ≤ x ∧ x < 1 ∧ RealZero d x ∧
      (∀ z : ℂ, x < z.re → twistFree d 18480 z) ∧
      ∀ Δ : ℝ, 0 < Δ → ∀ᶠ X : ℝ in atTop, Deep d 18480 x X Δ := by
  obtain ⟨x,hx,hu,hr,ht,hw,hp⟩ := peaks_of_twist h hd hρ hhalf
  have hv := density_pos 18480
  have hb : 1/2 < (1/2+x)/2 := by linarith
  have h₁ : (1/2+x)/2 < x := by linarith
  have hc := cap_of_corners hb.le (h d hd _ hb (h₁.trans hu))
  refine ⟨x,hx,hu,hr,ht,spread (by linarith) hu (by linarith) h₁ hc ?_⟩
  exact fun Δ => hp (7/2*density 18480) Δ (by positivity) (by linarith)

#print axioms valleys_of_twist
end AegisOmega.TwistEdge
