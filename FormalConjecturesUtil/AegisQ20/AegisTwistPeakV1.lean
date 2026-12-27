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

public import FormalConjecturesUtil.AegisQ20.AegisScaleV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q : ℕ} [NeZero q] {x M C Δ : ℝ}

lemma profile_lt {n : ℕ} (hn : 0 < n) (hc : 0 < C)
    (hu : C * profile 1 0 n < profile (negative d q) x n) :
    volume d q n < -(C * (n:ℝ)^x) := by
  have hp : 0 < (n:ℝ) := by positivity
  have ha : 0 ≤ surplus (volume d q) n - volume d q n :=
    sub_nonneg.mpr (le_max_left _ _)
  simp only [profile,if_neg hn.ne',Pi.one_apply,norm_one,zero_add,Real.rpow_one,
    negative,embed,Pi.sub_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
    Real.rpow_add_one hp.ne',div_mul_eq_div_div] at hu
  rw [← mul_div_assoc,mul_one,div_lt_div_iff_of_pos_right hp,lt_div_iff₀
    (Real.rpow_pos_of_pos hp _)] at hu
  unfold surplus at hu
  rcases le_total (volume d q n) 0 with h|h
  · rw [max_eq_right h] at hu
    linarith
  rw [max_eq_left h,sub_self] at hu
  exact False.elim ((mul_pos hc (Real.rpow_pos_of_pos hp _)).not_ge hu.le)

theorem peaks (h : Mass (profile (negative d q) x) M)
    (hc : 0 < C) (hm : C < M) (hΔ : 0 < Δ) :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, X < n ∧ (n:ℝ) < X^(1+Δ) ∧
      volume d q n < -(C * (n:ℝ)^x) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    all_windows harmonic_mass h (by simp [profile]) hc hm hΔ] with X hx he
  obtain ⟨n,h₁,h₂,h₃⟩ := he
  exact ⟨n,h₁,h₂,profile_lt (by exact_mod_cast hx.trans h₁) hc h₃⟩

theorem peaks_of_twist (h : SampleInput) (hd : d % 18480 = 9239)
    {ψ : DirichletCharacter ℂ 18480} {ρ : ℂ}
    (hρ : entireL (quadTwist ψ d) ρ = 0) (hhalf : 1/2 < ρ.re) :
    ∃ x : ℝ, ρ.re ≤ x ∧ x < 1 ∧ RealZero d x ∧
      (∀ z : ℂ, x < z.re → twistFree d 18480 z) ∧
      4*density 18480 ≤ weight d x ∧
      ∀ C Δ : ℝ, 0 < C → C < weight d x → 0 < Δ →
      ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, X < n ∧ (n:ℝ) < X^(1+Δ) ∧
        volume d 18480 n < -(C * (n:ℝ)^x) := by
  obtain ⟨x,hx,hu,hr,ht,hw,ha,hl,_⟩ := of_twist h hd hρ hhalf
  refine ⟨x,hx,hu,hr,ht,?_,fun _ _ hc hm hΔ =>
    peaks (has_mass (nonneg d 18480) ha.le hl) hc hm hΔ⟩
  simpa only [density,div_eq_mul_inv] using hw

#print axioms peaks_of_twist
end AegisOmega.TwistEdge
