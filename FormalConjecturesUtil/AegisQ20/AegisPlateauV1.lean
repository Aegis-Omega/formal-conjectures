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

public import FormalConjecturesUtil.AegisQ20.AegisBendV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {n k : ℕ} {x β Δ : ℝ}

lemma floor_valley (d q : ℕ) [Fact d.Prime] [NeZero q] (hn : 0 < n) (hx : 0 < x)
    (hu : x < 1)
    (h₀ : volume d q n < -(7/2 * density q * (n:ℝ)^x))
    (hh : ∀ t : ℕ, n ≤ t → t ≤ 3*n → volume d q t ≤ density q/2*(n:ℝ)^x)
    (hk : (k:ℝ) ≤ (n:ℝ)^((1+x)/2)) :
    volume d q (n+k) < -(density q/4 * ((n+k:ℕ):ℝ)^x) := by
  obtain ⟨hk₁,hk₂⟩ := radius hn hu.le hk
  have hp : 0 < (n:ℝ) := by positivity
  have hv := density_pos q
  have hc := hh (n+2*k) (by omega) (by omega)
  have h₁ := midpoint d q hn k
  have h₂ : 2*density q*(k:ℝ)^2 ≤ 2*density q*((n:ℝ)+k)*(n:ℝ)^x := by
    rw [mul_assoc (2*density q)]
    exact mul_le_mul_of_nonneg_left (hk₂.trans
      (mul_le_mul_of_nonneg_right (by simp) (by positivity))) (by positivity)
  have h₃ : volume d q (n+k) < -(density q/2 * (n:ℝ)^x) := by
    have hr : 0 < (n:ℝ)+k := by positivity
    apply lt_of_mul_lt_mul_left _ hr.le
    linarith only [h₁.trans h₂,mul_lt_mul_of_pos_left h₀ hr,mul_le_mul_of_nonneg_left hc hr.le]
  have hs : ((n+k:ℕ):ℝ)^x ≤ 2*(n:ℝ)^x := by
    have hl : ((n+k:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show n+k ≤ 2*n by omega)
    apply (Real.rpow_le_rpow (by positivity) hl hx.le).trans
    rw [Real.mul_rpow (by norm_num) hp.le]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) hu.le).trans_eq (Real.rpow_one 2)) (by positivity)
  exact h₃.trans_le (by linarith only [mul_le_mul_of_nonneg_left hs hv.le])

lemma widen (hΔ : 0 < Δ) :
    ∀ᶠ X : ℝ in atTop, 2*X^(1+Δ/2) ≤ X^(1+Δ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos hΔ)).eventually_ge_atTop 2] with X hx hl
  apply (mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos hx (1+Δ/2)).le).trans_eq
  rw [← Real.rpow_add hx,show Δ/2+(1+Δ/2) = 1+Δ by ring]

#print axioms floor_valley
end AegisOmega.TwistEdge
