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

public import FormalConjecturesUtil.AegisQ20.AegisAxisV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q : ℕ} [NeZero q] {z : ℂ} {x : ℝ}

lemma norm_bound {g : ℕ → ℂ} (hg : 0 ≤ g) {w : ℂ}
    (h : LSeries.abscissaOfAbsConv g < (w.re:EReal)) :
    ‖LSeries g w‖ ≤ (LSeries g (w.re:ℂ)).re := by
  have hu : Summable (LSeries.term g w) := LSeriesSummable_of_abscissaOfAbsConv_lt_re h
  have hr : Summable (LSeries.term g (w.re:ℂ)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h)
  unfold LSeries
  rw [Complex.re_tsum hr]
  refine (norm_tsum_le_tsum_norm hu.norm).trans_eq ?_
  refine tsum_congr (fun n => ?_)
  have hn := LSeries.term_nonneg (hg n) w.re
  have he := congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hn)
  rw [ofReal_re] at he
  rw [he,LSeries.norm_term_eq,LSeries.norm_term_eq,ofReal_re]

theorem vertical_bound (hd : d ≠ 2) (hcop : q.Coprime d)
    (hx : 1/2 < z.re) (hu : z.re < 1)
    (hf : LSeries.abscissaOfAbsConv (positive d q) < ((z.re+1:ℝ):EReal))
    (ht : ∀ t : ℝ, z.re < t → twistFree d q t) :
    ‖coefficient d q z‖ ≤ (coefficient d q (z.re:ℂ)).re := by
  have hh := negative_ceiling hd hcop hx.le hf.le ht
  have hv := boundary hd hcop hx hu hf ht
  have hr := boundary hd hcop (z:=(z.re:ℂ)) hx hu hf ht
  refine le_of_tendsto_of_tendsto hv.norm (continuous_re.continuousAt.tendsto.comp hr) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  have he : LSeries.abscissaOfAbsConv (negative d q) < ((stepR z r+1).re:EReal) := by
    refine hh.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    simp [stepR,hr']
  have eq : (((stepR z r+1).re):ℂ) = stepR z.re r + 1 := by simp [stepR]
  have hb := norm_bound (nonneg d q) he
  rw [eq] at hb
  simp only [Function.comp_apply,norm_mul,Complex.norm_of_nonneg hr'.le,
    mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul_of_nonneg_left hb hr'.le

lemma orders_positive (hd : RealZero d x) :
    0 < orderSum d 18480 (x:ℂ) := by
  obtain ⟨ψ,hψ⟩ := hd
  have hh : analyticOrderNatAt (entireL (quadTwist ψ d)) (x:ℂ) ≠ 0 :=
    fun he => (analyticOrderNatAt_entireL_eq_zero_iff _ _).mp he hψ
  exact (Nat.pos_of_ne_zero hh).trans_le (single_le_sum
    (f:=fun χ : DirichletCharacter ℂ 18480 => analyticOrderNatAt (entireL (quadTwist χ d)) x)
    (fun _ _ => Nat.zero_le _) (mem_univ ψ))

def weight (d : ℕ) [Fact d.Prime] (x : ℝ) :=
  (orderSum d 18480 x : ℝ) / (Nat.totient 18480:ℝ) / (x*(1-x))

lemma main_free (h : SampleInput) (hz : 1/2 < z.re) : countZeros 18480 z = 0 := by
  have h₀ (ψ : DirichletCharacter ℂ 18480) : analyticOrderNatAt (entireL ψ) z = 0 :=
    (analyticOrderNatAt_entireL_eq_zero_iff _ _).mpr (untwisted_of_samples h ψ hz)
  simp only [countZeros,h₀,sum_const_zero]

lemma coeff_real (h : SampleInput) (hx : 1/2 < x) (d : ℕ) [Fact d.Prime] :
    coefficient d 18480 (x:ℂ) = (weight d x : ℂ) := by
  simp only [coefficient,balance,main_free h (z:=(x:ℂ)) hx,Nat.cast_zero,sub_zero,
    weight,ofReal_div,ofReal_natCast,ofReal_mul,ofReal_sub,ofReal_one]

lemma positive_below (h : SampleInput) (hd : d % 18480 = 9239)
    (hx : 1/2 < x) (hu : x < 1) :
    LSeries.abscissaOfAbsConv (positive d 18480) < ((x+1:ℝ):EReal) := by
  obtain ⟨β,hb,hb'⟩ := exists_between hx
  exact (cap_convergence (cap_of_corners hb.le (h d hd β hb (hb'.trans hu)))).trans_lt
    (EReal.coe_lt_coe_iff.mpr (by linarith))

#print axioms vertical_bound
end AegisOmega.TwistEdge
