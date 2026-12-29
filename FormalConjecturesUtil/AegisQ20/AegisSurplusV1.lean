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

public import FormalConjecturesUtil.AegisQ20.AegisRemoveV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q : ℕ} [NeZero q] {x : ℝ} {z : ℂ}

def charge (d q : ℕ) [Fact d.Prime] [NeZero q] (x : ℝ) : ℝ :=
  ((orderSum d q x:ℝ) - countZeros q x) * density q / (x*(1-x))

lemma charge_eq (d q : ℕ) [Fact d.Prime] [NeZero q] (x : ℝ) :
    coefficient d q (x:ℂ) = (charge d q x:ℂ) := by
  simp only [charge,coefficient,balance,density,ofReal_sub,ofReal_mul,ofReal_inv,
    ofReal_natCast,ofReal_one,div_eq_mul_inv]

/-- The boundary value still exists when there are *cancelled* zeros
to the right. No character is required to be nonvanishing. -/
lemma boundary_conv (hd : d ≠ 2) (hcop : q.Coprime d)
    (hx : 1/2 < z.re) (hu : z.re < 1)
    (hf : LSeries.abscissaOfAbsConv (positive d q) < ((z.re+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv (negative d q) ≤ ((z.re+1:ℝ):EReal)) :
    Tendsto (fun r : ℝ => (r:ℂ) * LSeries (negative d q) (stepR z r + 1))
      (𝓝[>] (0:ℝ)) (𝓝 (coefficient d q z)) := by
  have h := vertical z
  have ht := h.mono_right nhdsWithin_le_nhds
  have ha : AnalyticAt ℂ (fun s => LSeries (positive d q) (s+1)) z :=
    (LSeries_analyticOnNhd _ (z+1) (by
      change LSeries.abscissaOfAbsConv (positive d q) < ((z+1).re:EReal)
      simpa using hf)).comp (f:=fun s : ℂ => s+1) (analyticAt_id.add analyticAt_const)
  have h0 : z ≠ 0 := ne_zero_of_re_pos (by linarith)
  have h1 : z ≠ 1 := fun e => hu.ne (by rw [e,one_re])
  have p := ((balance_limit d q hx).comp h).div (ht.mul (ht.const_sub 1))
    (mul_ne_zero h0 (sub_ne_zero.mpr h1.symm))
  have he := ((ht.sub_const z).mul (ha.continuousAt.tendsto.comp ht)).add p
  rw [sub_self,zero_mul,zero_add] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,h.eventually (numerator_meromorphic d q hx).eventually_analyticAt,
    ht.eventually (eventually_ne_nhds h0),ht.eventually (eventually_ne_nhds h1)] with r hr han h₀ h₁
  have hj : z.re < (stepR z r).re := by simpa [stepR] using (show 0 < r from hr)
  simp only [Pi.div_apply,Function.comp_apply]
  rw [interior_value hd hcop (signed_id d q) hx.le hf.le hg hj han,output,
    show stepR z r - z = r by unfold stepR;ring]
  have hsub := sub_ne_zero.mpr h₁.symm
  field_simp
  ring

lemma asymmetry (hd : d ≠ 2) (hcop : q.Coprime d)
    (hx : 1/2 < x) (hu : x < 1)
    (hf : LSeries.abscissaOfAbsConv (positive d q) < ((x+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv (negative d q) = ((x+1:ℝ):EReal)) :
    countZeros q x < orderSum d q x ∧ 4*density q < charge d q x ∧
    Mass (profile (negative d q) x) (charge d q x) := by
  have hh := boundary_conv (z:=x) hd hcop hx hu hf hg.le
  rw [charge_eq] at hh
  have hb := has_mass (nonneg d q) hg.le hh
  have hne := analytic_blocks_edge hd hcop hx hu hf hg
  have hn : 0 ≤ charge d q x := by
    refine ge_of_tendsto hb.lim ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (show 0 < r from hr).le
      (tsum_nonneg fun n => mul_nonneg (hb.nonneg n) (Real.exp_pos _).le)
  have ht : 0 < x*(1-x) := mul_pos (by linarith) (by linarith)
  have hv := density_pos q
  have hlt : countZeros q x < orderSum d q x := by
    rcases lt_trichotomy (countZeros q x) (orderSum d q x) with h|h|h
    · exact h
    · exact False.elim (hne (by simp [balance,h]))
    exact False.elim ((div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr h)) hv) ht).not_ge hn)
  refine ⟨hlt,?_,hb⟩
  have hf' : (1:ℝ) ≤ (orderSum d q x:ℝ) - countZeros q x := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hlt
  rw [charge,lt_div_iff₀ ht]
  have hs := sq_pos_of_pos (show 0 < 2*x-1 by linarith)
  nlinarith only [mul_pos hs hv,mul_le_mul_of_nonneg_right hf' hv.le]

#print axioms asymmetry
end AegisOmega.TwistEdge
