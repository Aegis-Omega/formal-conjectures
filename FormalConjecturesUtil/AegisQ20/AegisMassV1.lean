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

public import FormalConjecturesUtil.AegisQ20.AegisRatioV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {x : ℝ}

lemma weight_floor (hx : 1/2 < x) (hu : x < 1) (hr : RealZero d x) :
    4/(Nat.totient 18480:ℝ) ≤ weight d x := by
  have h₁ : 0 < (Nat.totient 18480:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by decide : 0 < (18480:ℕ))
  have h₂ : (1:ℝ) ≤ orderSum d 18480 x := by
    exact_mod_cast (orders_positive hr : 1 ≤ orderSum d 18480 x)
  have hx₀ : 0 < x*(1-x) := mul_pos (by linarith) (by linarith)
  rw [weight,le_div_iff₀ hx₀,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (2*x-1)]) h₁.le

lemma pole_abscissa {g : ℕ → ℂ} {w : ℝ} (hw : 0 < w)
    (hh : LSeries.abscissaOfAbsConv g ≤ ((x+1:ℝ):EReal))
    (hlim : Tendsto (fun r : ℝ => (r:ℂ) * LSeries g (stepR x r+1))
      (𝓝[>] (0:ℝ)) (𝓝 (w:ℂ))) :
    LSeries.abscissaOfAbsConv g = ((x+1:ℝ):EReal) := by
  refine hh.eq_or_lt.resolve_right fun he => ?_
  have hz : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (from_right 0).mono_right nhdsWithin_le_nhds
  have hv := (vertical (x:ℂ)).mono_right nhdsWithin_le_nhds
  have h := hz.mul ((positives he).continuousAt.tendsto.comp hv)
  rw [zero_mul] at h
  exact hw.ne' (ofReal_eq_zero.mp (tendsto_nhds_unique hlim h))

theorem real_mass (h : SampleInput) (hd : d % 18480 = 9239)
    (hx : 1/2 < x) (hu : x < 1) (hr : RealZero d x)
    (ht : ∀ z : ℂ, x < z.re → twistFree d 18480 z) :
    LSeries.abscissaOfAbsConv (negative d 18480) = ((x+1:ℝ):EReal) ∧
    Tendsto (fun r : ℝ => (r:ℂ) * LSeries (negative d 18480) (stepR x r + 1))
      (𝓝[>] (0:ℝ)) (𝓝 (weight d x:ℂ)) ∧
    ∀ z : ℂ, z.re = x → ‖coefficient d 18480 z‖ ≤ weight d x := by
  obtain ⟨_,hcop⟩ := residue_class hd
  have hd' : d ≠ 2 := by omega
  have hf := positive_below h hd hx hu
  have ht' : ∀ t : ℝ, x < t → twistFree d 18480 t := fun t he => ht _ he
  have hl := boundary (z:=(x:ℂ)) hd' hcop hx hu hf ht'
  rw [coeff_real h hx] at hl
  have hg := negative_ceiling hd' hcop hx.le hf.le ht'
  have hw : 0 < weight d x := lt_of_lt_of_le (div_pos (by norm_num)
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by decide)))) (weight_floor hx hu hr)
  refine ⟨pole_abscissa hw hg hl,hl,?_⟩
  intro z hzx
  subst x
  have hb := vertical_bound (z:=z) hd' hcop hx hu hf ht'
  rwa [coeff_real h hx,ofReal_re] at hb

theorem of_twist (h : SampleInput) (hd : d % 18480 = 9239)
    {ψ : DirichletCharacter ℂ 18480} {ρ : ℂ}
    (hρ : entireL (quadTwist ψ d) ρ = 0) (hhalf : 1/2 < ρ.re) :
    ∃ x : ℝ, ρ.re ≤ x ∧ x < 1 ∧ RealZero d x ∧
      (∀ z : ℂ, x < z.re → twistFree d 18480 z) ∧
      4/(Nat.totient 18480:ℝ) ≤ weight d x ∧
      LSeries.abscissaOfAbsConv (negative d 18480) = ((x+1:ℝ):EReal) ∧
      Tendsto (fun r : ℝ => (r:ℂ) * LSeries (negative d 18480) (stepR x r + 1))
        (𝓝[>] (0:ℝ)) (𝓝 (weight d x:ℂ)) ∧
      ∀ z : ℂ, z.re = x → ‖coefficient d 18480 z‖ ≤ weight d x := by
  obtain ⟨x,hx,hu,hr,ht⟩ := edge h hd hρ hhalf
  have hv := hhalf.trans_le hx
  exact ⟨x,hx,hu,hr,ht,weight_floor hv hu hr,real_mass h hd hv hu hr ht⟩

#print axioms of_twist
end AegisOmega.TwistEdge
