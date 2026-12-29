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

public import FormalConjecturesUtil.AegisQ20.AegisDominationV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q n : ℕ} [NeZero q] {β C : ℝ}

def High (d q : ℕ) [Fact d.Prime] [NeZero q] (β C : ℝ) (n : ℕ) : Prop :=
  (∀ k : ℕ, (k:ℝ) ≤ (n:ℝ)^((1+β)/2) →
    C * ((n+k:ℕ):ℝ)^β < volume d q (n+k)) ∨
  (∀ k : ℕ, (k:ℝ) ≤ (n:ℝ)^((1+β)/2) →
    C * ((n-k:ℕ):ℝ)^β < volume d q (n-k))

lemma rise (hn : 0 < n) (hβ : 0 ≤ β) (hu : β ≤ 1) (hc : 0 ≤ C)
    (hh : (2*C+density q)*(n:ℝ)^β < volume d q n)
    {t : ℕ} (ht : t ≤ 2*n)
    (hh' : ((t:ℝ)-n)^2 ≤ (n:ℝ)*(n:ℝ)^β)
    (hs : 0 ≤ ((t:ℝ)-n)*slope (flow d q) (offset d q) n) :
    C * (t:ℝ)^β < volume d q t := by
  have hp : 0 < (n:ℝ) := by positivity
  have hv := density_pos q
  have ha (i : ℕ) (hi : 0 < i) : -density q ≤ flow d q i := by
    rw [flow,if_neg hi.ne']
    linarith [New.lambdaKResidueClass_nonneg d q i]
  have h₁ := tangent hv.le ha (offset d q) hn t
  have h₂ : 2*C*(n:ℝ)^β < volume d q t := by
    unfold volume at hh ⊢
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [h₁,mul_lt_mul_of_pos_left hh hp,mul_le_mul_of_nonneg_left hh' hv.le,
      mul_nonneg hp.le hs]
  refine lt_of_le_of_lt ?_ h₂
  rw [mul_comm 2 C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (Real.rpow_le_rpow (by positivity) (show (t:ℝ) ≤ 2*n by exact_mod_cast ht) hβ).trans
  rw [Real.mul_rpow (by norm_num) hp.le]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq (Real.rpow_one 2)) (by positivity)

theorem positive_runs (d q : ℕ) [Fact d.Prime] [NeZero q]
    (hβ : 0 ≤ β) (hu : β ≤ 1) (hf : ¬ Cap (volume d q) β)
    (C : ℝ) (hc : 0 ≤ C) :
    ∃ᶠ n : ℕ in atTop, High d q β C n := by
  have hv := density_pos q
  have hz : ∃ᶠ n : ℕ in atTop, (2*C+density q)*(n:ℝ)^β < volume d q n := by
    intro hh
    apply hf
    refine ⟨_,show 0 ≤ 2*C+density q by positivity,?_⟩
    filter_upwards [hh] with n he using le_of_not_gt he
  refine (hz.and_eventually (eventually_gt_atTop (0:ℕ))).mono fun n h => ?_
  obtain ⟨hh,hn⟩ := h
  rcases le_total 0 (slope (flow d q) (offset d q) n) with hs|hs
  · left
    intro k hk
    obtain ⟨hl,hsq⟩ := radius hn hu hk
    apply rise hn hβ hu hc hh (by omega)
    · simpa using hsq
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.le_add_right n k))) hs
  right
  intro k hk
  obtain ⟨hl,hsq⟩ := radius hn hu hk
  apply rise hn hβ hu hc hh (by omega)
  · rw [Nat.cast_sub hl,sub_right_comm,sub_self,zero_sub,neg_sq]
    exact hsq
  exact mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr (by exact_mod_cast (Nat.sub_le n k))) hs

#print axioms positive_runs
end AegisOmega.TwistEdge
