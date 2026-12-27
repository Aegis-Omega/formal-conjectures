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

public import FormalConjecturesUtil.AegisQ20.AegisBumpV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {b a : ℕ → ℝ} {A M r η C : ℝ}

lemma w_le (hr : 0 < r) (n : ℕ) : w r n ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  by_cases hn : n = 0
  · simp [hn]
  exact neg_nonpos.mpr (mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn))))

lemma detected {k n : ℕ} (ha : Mass a A) (hb : Mass b M)
    (hr : 0 < r) (hc : 0 < C) (hη : 0 < η)
    (h : C * η^2 * test a k k r n < bump b k η r n) :
    |w r n - 1/2| < η ∧ C*a n < b n := by
  have hw : 0 < w r n := Real.exp_pos _
  have he := sub_nonneg.mpr (w_le hr n)
  have hbn := hb.nonneg n
  have han := ha.nonneg n
  have hu : 0 < η^2 - (w r n - 1/2)^2 := by
    by_contra! hneg
    have hge : 0 ≤ C * η^2 * test a k k r n := by unfold test; positivity
    exact (hge.trans_lt h).not_ge (mul_nonpos_of_nonneg_of_nonpos
      (by unfold test; positivity) hneg)
  constructor
  · rw [← sq_lt_sq₀ (abs_nonneg _) hη.le,sq_abs]
    exact sub_pos.mp hu
  by_contra! ho
  apply h.not_ge
  calc
    _ ≤ test b k k r n * η^2 := mul_le_mul_of_nonneg_left (sub_le_self _
      (sq_nonneg _)) (by unfold test; positivity)
    _ ≤ (C * a n * (w r n)^(k+1) * (1-w r n)^k) * η^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ho (by positivity)) (by positivity)) (by positivity)
    _ = _ := by unfold test; ring

theorem extraction (ha : Mass a 1) (hb : Mass b M)
    (hc : 0 < C) (hm : C < M) (hη : 0 < η) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ n : ℕ, |w r n - 1/2| < η ∧ C*a n < b n := by
  obtain ⟨k,hk⟩ := local_order hη hm
  have hv := ((moments ha k k).const_mul (C*η^2)).eventually_lt (bump_mass hb k η) hk
  filter_upwards [self_mem_nhdsWithin,hv] with r hr hl
  change 0 < r at hr
  by_contra! h
  apply hl.not_ge
  have hh (n : ℕ) : bump b k η r n ≤ C*η^2*test a k k r n := by
    by_contra! hh
    obtain ⟨hx,hy⟩ := detected ha hb hr hc hη hh
    exact hy.not_ge (h n hx)
  have hh' := (bump_summable hb hr k η).tsum_le_tsum hh
    ((test_summable ha hr k k).mul_left (C*η^2))
  rw [tsum_mul_left] at hh'
  rw [mul_left_comm (C*η^2)]
  exact mul_le_mul_of_nonneg_left hh' hr.le

#print axioms extraction
end AegisOmega.TwistEdge
