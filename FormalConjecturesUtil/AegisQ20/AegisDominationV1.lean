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

public import FormalConjecturesUtil.AegisQ20.AegisSurplusV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q : ℕ} [NeZero q] {x β : ℝ} {s : ℂ}

lemma cancel_above (hd : d ≠ 2) (hcop : q.Coprime d) (hx : 1/2 ≤ x)
    (hf : LSeries.abscissaOfAbsConv (positive d q) ≤ ((x+1:ℝ):EReal))
    (hg : LSeries.abscissaOfAbsConv (negative d q) ≤ ((x+1:ℝ):EReal))
    (hs : x < s.re) : orderSum d q s = countZeros q s := by
  have he := germ d q hd hcop (signed_id d q) hx hf hg hs
  have h₀ : Tendsto (fun z : ℂ => (z-s) * numerator d q z) (𝓝[≠] s) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => (z-s) * output (positive d q) (negative d q) z) s :=
      (continuousAt_id.sub continuousAt_const).mul (analytic_output hf hg hs).continuousAt
    have h : Tendsto (fun z : ℂ => (z-s) * output (positive d q) (negative d q) z)
        (𝓝[≠] s) (𝓝 0) := by
      simpa only [sub_self, zero_mul] using hc.continuousWithinAt (s:={s}ᶜ) |>.tendsto
    apply h.congr'
    filter_upwards [he] with z hz using by rw [hz]
  have h₁ := tendsto_nhds_unique (balance_limit d q (hx.trans_lt hs)) h₀
  have hp : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h₂ := sub_eq_zero.mp ((div_eq_zero_iff.mp h₁).resolve_right hp)
  exact_mod_cast h₂

lemma opposite_edge (hd : d ≠ 2) (hcop : q.Coprime d)
    (hb : 1/2 ≤ β) (hf : LSeries.abscissaOfAbsConv (positive d q) ≤ ((β+1:ℝ):EReal))
    (hg : ((β+1:ℝ):EReal) < LSeries.abscissaOfAbsConv (negative d q)) :
    ∃ x : ℝ, β < x ∧ x < 1 ∧
      LSeries.abscissaOfAbsConv (negative d q) = ((x+1:ℝ):EReal) := by
  have ht (x : ℝ) (hx : 1 ≤ x) : twistFree d q x := by
    intro ψ
    have hne := quadTwist_ne_one ψ d hd hcop
    rw [entireL, if_neg hne]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (Or.inl hne) hx
  have hf' := hf.trans_lt hg
  have hu : LSeries.abscissaOfAbsConv (negative d q) < ⊤ := by
    by_cases hb' : β ≤ 1
    · exact (negative_ceiling hd hcop (x:=1) (by norm_num)
        (hf.trans (EReal.coe_le_coe_iff.mpr (by linarith))) (fun t h => ht t h.le)).trans_lt
          (EReal.coe_lt_top _)
    exact (negative_ceiling hd hcop hb hf
      (fun t h => ht t (by linarith))).trans_lt (EReal.coe_lt_top _)
  generalize e : LSeries.abscissaOfAbsConv (negative d q) = r at hg hu hf'
  cases r with
  | bot => exact False.elim (hg.not_ge bot_le)
  | top => exact False.elim (hu.false)
  | coe a =>
    have hv : β < a-1 := by linarith [EReal.coe_lt_coe_iff.mp hg]
    refine ⟨a-1,hv,?_,by simp⟩
    by_contra! h
    exact left_forbidden hd hcop (signed_id d q) (nonneg d q) (hb.trans_lt hv)
      (by simpa using hf') (by simpa using e) (ht _ h)

def MatchedAbove (d q : ℕ) [Fact d.Prime] [NeZero q] (β : ℝ) : Prop :=
  ∀ z : ℂ, β < z.re → orderSum d q z = countZeros q z

theorem excess_of_cap (hd : d ≠ 2) (hcop : q.Coprime d) (hb : 1/2 ≤ β)
    (hc : Cap (volume d q) β) (hu : ¬MatchedAbove d q β) :
    ∃ x : ℝ, β < x ∧ x < 1 ∧ MatchedAbove d q x ∧
      countZeros q x < orderSum d q x ∧ 4*density q < charge d q x ∧
      Mass (profile (negative d q) x) (charge d q x) ∧
      ∀ Δ : ℝ, 0 < Δ → ∀ᶠ X : ℝ in atTop, Deep d q x X Δ := by
  have hf := cap_convergence hc
  have hg : ((β+1:ℝ):EReal) < LSeries.abscissaOfAbsConv (negative d q) :=
    lt_of_not_ge fun h => hu fun _ hs => cancel_above hd hcop hb hf h hs
  obtain ⟨x,hx,h₁,he⟩ := opposite_edge hd hcop hb hf hg
  have h₂ := hf.trans_lt (hg.trans_eq he)
  obtain ⟨ho,ha,hm⟩ := asymmetry hd hcop (hb.trans_lt hx) h₁ h₂ he
  have hv := density_pos q
  have hβ : 0 ≤ β := by linarith
  refine ⟨x,hx,h₁,fun _ hs => cancel_above hd hcop (hb.trans hx.le) h₂.le he.le hs,
    ho,ha,hm,spread (hβ.trans_lt hx) h₁ hβ hx hc ?_⟩
  exact fun _ hΔ => peaks hm (by positivity) (by linarith) hΔ

#print axioms excess_of_cap
end AegisOmega.TwistEdge
