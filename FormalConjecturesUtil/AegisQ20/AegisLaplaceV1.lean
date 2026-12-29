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

public import FormalConjecturesUtil.AegisQ20.AegisMassV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


def w (r : ℝ) (n : ℕ) := Real.exp (-(r * Real.log n))

def profile (g : ℕ → ℂ) (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ‖g n‖ / (n:ℝ)^(x+1)

structure Mass (b : ℕ → ℝ) (M : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ b n
  sum : ∀ r : ℝ, 0 < r → Summable (fun n => b n * w r n)
  lim : Tendsto (fun r => r * ∑' n, b n * w r n) (𝓝[>] (0:ℝ)) (𝓝 M)

variable {x M r : ℝ} {g : ℕ → ℂ}

lemma weight_rule (x r : ℝ) {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    a / (n:ℝ)^(x+r+1) = a / (n:ℝ)^(x+1) * w r n := by
  have ht : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [show x+r+1=x+1+r by ring, Real.rpow_add ht,
    Real.rpow_def_of_pos ht r,w,Real.exp_neg,mul_comm r]
  ring

lemma raw_term (g : ℕ → ℂ) (x r : ℝ) (n : ℕ) :
    ‖LSeries.term g (stepR x r + 1) n‖ = profile g x n * w r n := by
  rw [LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn,profile]
  simp only [stepR,add_re,one_re,ofReal_re,profile,if_neg hn,weight_rule x r hn]

theorem has_mass (hn : 0 ≤ g)
    (ha : LSeries.abscissaOfAbsConv g ≤ ((x+1:ℝ):EReal))
    (hl : Tendsto (fun r : ℝ => (r:ℂ) * LSeries g (stepR x r+1))
      (𝓝[>] (0:ℝ)) (𝓝 (M:ℂ))) : Mass (profile g x) M := by
  have hs (r : ℝ) (hr : 0 < r) : Summable (LSeries.term g (stepR x r + 1)) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    apply ha.trans_lt
    apply EReal.coe_lt_coe_iff.mpr
    simp [stepR,hr]
  refine ⟨fun n => ?_,fun r hr => ?_,?_⟩
  · unfold profile
    split <;> positivity
  · exact (hs r hr).norm.congr fun n => raw_term g x r n
  apply ((continuous_re.continuousAt.tendsto.comp hl) :
    Tendsto _ _ (𝓝 (M:ℂ).re)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,LSeries]
  rw [Complex.re_tsum (hs r hr)]
  congr 1
  refine tsum_congr (fun n => ?_)
  have h : 0 ≤ LSeries.term g (stepR x r + 1) n := by
    rw [show stepR x r+1 = ((x+r+1:ℝ):ℂ) by simp [stepR]]
    exact LSeries.term_nonneg (hn n) _
  exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg h)).trans (raw_term g x r n)

theorem harmonic_mass : Mass (profile 1 0) 1 := by
  apply has_mass zero_le_one
  · simp [LSeries.abscissaOfAbsConv_one]
  rw [ofReal_one]
  apply (riemannZeta_residue_one.comp (vertical 1)).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change (stepR 1 r - 1) * riemannZeta (stepR 1 r) = _
  have he : stepR (0:ℝ) r + 1 = stepR 1 r := by simp [stepR,add_comm]
  rw [he,show stepR 1 r - 1 = r by simp [stepR],LSeries_one_eq_riemannZeta]
  simp [stepR,show 0 < r from hr]

#print axioms has_mass
#print axioms harmonic_mass
end AegisOmega.TwistEdge
