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

public import FormalConjecturesUtil.AegisQ20.AegisGapInputV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


def RealZero (d : ℕ) [Fact d.Prime] (x : ℝ) :=
  ∃ ψ : DirichletCharacter ℂ 18480, entireL (quadTwist ψ d) x = 0

lemma closed_real (d : ℕ) [Fact d.Prime] : IsClosed {x : ℝ | RealZero d x} := by
  have hc (ψ : DirichletCharacter ℂ 18480) :
      Continuous (fun x : ℝ => entireL (quadTwist ψ d) x) :=
    (continuous_iff_continuousAt.mpr (fun z => (analyticAt_entireL (quadTwist ψ d) z).continuousAt)).comp
      continuous_ofReal
  unfold RealZero
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite (fun ψ => isClosed_eq (hc ψ) continuous_const)

/-- Any violating twist forces one attained real extremum for *all*
twists of the same d, including nonreal zeros with that real part. -/
theorem edge (h : SampleInput) (hd : d % 18480 = 9239)
    {ψ : DirichletCharacter ℂ 18480} {ρ : ℂ}
    (hρ : entireL (quadTwist ψ d) ρ = 0) (hhalf : 1/2 < ρ.re) :
    ∃ x : ℝ, ρ.re ≤ x ∧ x < 1 ∧ RealZero d x ∧
      ∀ z : ℂ, x < z.re → twistFree d 18480 z := by
  obtain ⟨b,hb,hb'⟩ := exists_real_zero_of_samples h hd hρ le_rfl (by norm_num) hhalf
  have below (u : ℝ) (hu : RealZero d u) : u < 1 := by
    obtain ⟨χ,hχ⟩ := hu
    by_contra! he
    exact twistFree_of_one_le hd (s:=(u:ℂ)) he χ hχ
  let A := Set.Icc (1/2:ℝ) 1 ∩ {x : ℝ | RealZero d x}
  have hA : IsCompact A := isCompact_Icc.inter_right (closed_real d)
  have hm : b ∈ A := ⟨⟨hb.le,(below b hb').le⟩,hb'⟩
  obtain ⟨x,hx,ht⟩ := hA.exists_isMaxOn ⟨b,hm⟩ continuous_id.continuousOn
  have h₁ := below x hx.2
  have he : ∀ z : ℂ, x < z.re → twistFree d 18480 z := by
    intro z hz
    refine twistFree_of_samples h hd hx.1.1 h₁ ?_ hz
    intro u hu χ hz'
    have hu' : RealZero d u := ⟨χ,hz'⟩
    exact hu.not_ge (ht (show u ∈ A from ⟨⟨hx.1.1.trans hu.le,(below u hu').le⟩,hu'⟩))
  exact ⟨x,le_of_not_gt (fun hlt => he _ hlt ψ hρ),h₁,hx.2,he⟩

#print axioms edge
variable {q : ℕ} [NeZero q] {β x : ℝ} {z : ℂ}

def positive (d q : ℕ) [Fact d.Prime] [NeZero q] : ℕ → ℂ :=
  embed (surplus (volume d q))

def negative (d q : ℕ) [Fact d.Prime] [NeZero q] : ℕ → ℂ :=
  embed (surplus (volume d q) - volume d q)

def orderSum (d q : ℕ) [Fact d.Prime] [NeZero q] (s : ℂ) : ℕ :=
  ∑ ψ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL (quadTwist ψ d)) s

def balance (d q : ℕ) [Fact d.Prime] [NeZero q] (s : ℂ) : ℂ :=
  ((orderSum d q s:ℂ) - countZeros q s) / q.totient

lemma signed_id (d q : ℕ) [Fact d.Prime] [NeZero q] :
    embed (volume d q) = positive d q - negative d q := by
  ext n
  simp [positive,negative,embed]

lemma nonneg (d q : ℕ) [Fact d.Prime] [NeZero q] : 0 ≤ negative d q := by
  intro n
  have hle : volume d q n ≤ surplus (volume d q) n := le_max_left _ _
  exact nonneg_iff.mpr ⟨by simpa only [negative,embed,Pi.sub_apply,ofReal_re] using sub_nonneg.mpr hle,
    by simp [negative,embed]⟩

lemma negative_ceiling (hd : d ≠ 2) (hcop : q.Coprime d) (hx : 1/2 ≤ x)
    (hs : LSeries.abscissaOfAbsConv (positive d q) ≤ ((x+1:ℝ):EReal))
    (ht : ∀ t : ℝ, x < t → twistFree d q t) :
    LSeries.abscissaOfAbsConv (negative d q) ≤ ((x+1:ℝ):EReal) := by
  apply negative_part hd hcop (signed_id d q) (nonneg d q) hx hs _ ht
  have hm : Moderate 1 (surplus (volume d q) - volume d q) := by
    have hh : Moderate 1 (volume d q) := (slope_small d q (offset d q)).next
    obtain ⟨C,hc,hr⟩ := hh
    refine ⟨C,hc,fun n hn => le_trans (b:=|volume d q n|) ?_ (hr n hn)⟩
    simp only [Pi.sub_apply,surplus]
    rcases le_total (volume d q n) 0 with h|h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  exact hm.abscissa.trans_lt (EReal.coe_lt_top _)

lemma balance_limit (d q : ℕ) [Fact d.Prime] [NeZero q] (hz : 1/2 < z.re) :
    Tendsto (fun s : ℂ => (s-z)*numerator d q s) (𝓝[≠] z) (𝓝 (balance d q z)) := by
  have hr : Tendsto (fun s : ℂ => (s-z)*residual d q s) (𝓝[≠] z) (𝓝 0) := by
    have ha : ContinuousAt (fun s : ℂ => (s-z)*residual d q s) z :=
      (continuousAt_id.sub continuousAt_const).mul (residual_analytic d q hz).continuousAt
    simpa only [sub_self,zero_mul] using ha.continuousWithinAt (s:={z}ᶜ) |>.tendsto
  have h := (tendsto_sub_mul_logDerivMean (d:=d) (q:=q) z).add hr
  simpa only [numerator,mul_add,add_zero,balance,orderSum,countZeros,Nat.cast_sum,sum_sub_distrib] using h

def stepR (z : ℂ) (r : ℝ) := z + (r:ℂ)

lemma vertical (z : ℂ) : Tendsto (stepR z) (𝓝[>] (0:ℝ)) (𝓝[≠] z) := by
  have h := ((from_right 0).mono_right nhdsWithin_le_nhds).const_add z
  rw [ofReal_zero,add_zero] at h
  refine tendsto_nhdsWithin_iff.mpr ⟨h,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  change z+(r:ℂ) ≠ z
  exact fun e => hr.ne' (ofReal_eq_zero.mp (add_eq_left.mp e))

def coefficient (d q : ℕ) [Fact d.Prime] [NeZero q] (z : ℂ) :=
  balance d q z / (z*(1-z))

/-- Exact signed residue at every ordinate on a boundary. The hypotheses refer
only to one side of one sequence and the real axis, at one fixed modulus. -/
theorem boundary (hd : d ≠ 2) (hcop : q.Coprime d)
    (hx : 1/2 < z.re) (hu : z.re < 1)
    (hf : LSeries.abscissaOfAbsConv (positive d q) < ((z.re+1:ℝ):EReal))
    (ht : ∀ t : ℝ, z.re < t → twistFree d q t) :
    Tendsto (fun r : ℝ => (r:ℂ) * LSeries (negative d q) (stepR z r + 1))
      (𝓝[>] (0:ℝ)) (𝓝 (coefficient d q z)) := by
  have hg := negative_ceiling hd hcop hx.le hf.le ht
  have hv := vertical z
  have ha := hv.mono_right nhdsWithin_le_nhds
  have hz : z*(z-1) ≠ 0 := mul_ne_zero (ne_zero_of_re_pos (by linarith))
    (sub_ne_zero.mpr (fun he => by rw [he,one_re] at hu;exact lt_irrefl _ hu))
  have hf' : AnalyticAt ℂ (fun s => LSeries (positive d q) (s+1)) z :=
    (LSeries_analyticOnNhd (positive d q) (z+1) (by
      change _ < ((z+1).re:EReal)
      simpa using hf)).comp (f:=fun s : ℂ => s+1) (analyticAt_id.add analyticAt_const)
  have hz' : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (from_right 0).mono_right nhdsWithin_le_nhds
  have h₁ := hz'.mul (hf'.continuousAt.tendsto.comp ha)
  have h₂ := ((balance_limit d q hx).comp hv).div (ha.mul (ha.sub_const 1)) hz
  have he := h₁.sub h₂
  rw [zero_mul,zero_sub,← div_neg,show -(z*(z-1))=z*(1-z) by ring] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin,hv.eventually (numerator_meromorphic d q hx).eventually_analyticAt,
    ha.eventually (eventually_ne_nhds (left_ne_zero_of_mul hz)),
    ha.eventually (eventually_ne_nhds (sub_ne_zero.mp (right_ne_zero_of_mul hz)))] with r hr han h0 h1
  have ht' : z.re < (stepR z r).re := by simpa [stepR] using (show 0 < r from hr)
  simp only [Pi.div_apply,Function.comp_apply]
  rw [interior_value hd hcop (signed_id d q) hx.le hf.le hg ht' han,output]
  rw [show stepR z r - z = (r:ℂ) by unfold stepR;ring]
  rw [← mul_assoc (r:ℂ),mul_comm (r:ℂ) (stepR z r*(stepR z r-1)),mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero h0 (sub_ne_zero.mpr h1))]
  ring

#print axioms boundary
end AegisOmega.TwistEdge
