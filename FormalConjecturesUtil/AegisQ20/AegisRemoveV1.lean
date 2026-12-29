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

public import FormalConjecturesUtil.AegisQ20.AegisTwistValleyV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q : ℕ} [NeZero q] {x : ℝ} {z : ℂ}

lemma remove_zero_residue {F : ℂ → ℂ} (hm : MeromorphicAt F z)
    (hr : Tendsto (fun s => (s-z)*F s) (𝓝[≠] z) (𝓝 0)) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J z ∧ ∀ᶠ s in 𝓝[≠] z, J s = F s := by
  let H := fun s => (s-z)*F s
  have ha : AnalyticAt ℂ H z := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [hm.eventually_analyticAt] with s hs
      exact (differentiableAt_id.sub_const z).mul hs.differentiableAt
    rw [continuousAt_iff_punctured_nhds,show H z = 0 by simp [H]]
    exact hr
  have hu := isOpen_analyticAt ℂ H
  have hj : AnalyticAt ℂ (dslope H z) z :=
    ((Complex.differentiableOn_dslope (hu.mem_nhds ha)).mpr
      (show DifferentiableOn ℂ H _ from
        fun s (h : AnalyticAt ℂ H s) => h.differentiableAt.differentiableWithinAt)).analyticAt
          (hu.mem_nhds ha)
  refine ⟨_,hj,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ z at hs
  rw [dslope_of_ne _ hs,slope_def_field,show H z = 0 by simp [H],sub_zero]
  exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)

lemma analytic_blocks_edge (hd : d ≠ 2) (hcop : q.Coprime d)
    (hx : 1/2 < x) (hu : x < 1)
    (hf : LSeries.abscissaOfAbsConv (positive d q) < ((x+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv (negative d q) = ((x+1:ℝ):EReal)) :
    balance d q (x:ℂ) ≠ 0 := by
  intro he
  have hh := balance_limit d q (z:=(x:ℂ)) hx
  rw [he] at hh
  obtain ⟨J,hj,hJ⟩ := remove_zero_residue (numerator_meromorphic d q (s:=x) hx) hh
  have hx₀ : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
  have hx₁ : (x:ℂ) ≠ 1 := by exact_mod_cast hu.ne
  let t := fun z : ℂ => z - 1
  have ht : t (↑(x+1:ℝ)) = (x:ℂ) := by simp [t]
  have hat : AnalyticAt ℂ t (↑(x+1:ℝ)) := analyticAt_id.sub analyticAt_const
  let H := fun z : ℂ => LSeries (positive d q) z - J (t z) / (t z * (t z - 1))
  have ha : AnalyticAt ℂ H (↑(x+1:ℝ)) := by
    rw [← ht] at hj
    exact (LSeries_analyticOnNhd _ _ (by simpa using hf)).sub
      ((hj.comp (f:=t) hat).div (hat.mul (hat.sub analyticAt_const))
        (by rw [ht];exact mul_ne_zero hx₀ (sub_ne_zero.mpr hx₁)))
  apply landau (nonneg d q) hg ha
  have hj' := hJ.and (numerator_meromorphic d q (s:=x) hx).eventually_analyticAt
  rw [eventually_nhdsWithin_iff] at hj'
  have hc : Tendsto t (𝓝 (↑(x+1:ℝ) : ℂ)) (𝓝 (x:ℂ)) := ht ▸ hat.continuousAt.tendsto
  filter_upwards [hc.eventually hj',hc.eventually (eventually_ne_nhds hx₀),
    hc.eventually (eventually_ne_nhds hx₁)] with z hz h₀ h₁
  intro h
  have hl : x < (t z).re := by simp only [t,sub_re,one_re]; linarith
  obtain ⟨hz',hn⟩ := hz (show t z ≠ x from fun heq => by rw [heq,ofReal_re] at hl; exact hl.false)
  have hv := interior_value hd hcop (signed_id d q) hx.le hf.le hg.le hl hn
  dsimp only [H]
  rw [hz',hv,output,show t z+1 = z by simp [t],mul_div_cancel_left₀ _
    (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))]
  ring

#print axioms analytic_blocks_edge
end AegisOmega.TwistEdge
