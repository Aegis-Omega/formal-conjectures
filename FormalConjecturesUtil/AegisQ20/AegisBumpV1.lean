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

public import FormalConjecturesUtil.AegisQ20.AegisMomentsV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {b a : ℕ → ℝ} {M r η C : ℝ}

def bump (b : ℕ → ℝ) (k : ℕ) (η r : ℝ) (n : ℕ) :=
  test b k k r n * (η^2 - (w r n - 1/2)^2)

lemma bump_id (b : ℕ → ℝ) (k : ℕ) (η r : ℝ) :
    bump b k η r = fun n => (test b (k+1) k r n - test b (k+2) k r n)
      + (η^2 - 1/4)*test b k k r n := by
  funext n
  simp only [bump,test,pow_succ]
  ring

lemma bump_summable (h : Mass b M) (hr : 0 < r) (k : ℕ) (η : ℝ) :
    Summable (bump b k η r) := by
  rw [bump_id]
  exact ((test_summable h hr (k+1) k).sub (test_summable h hr (k+2) k)).add
    ((test_summable h hr k k).mul_left _)

lemma bump_mass (h : Mass b M) (k : ℕ) (η : ℝ) :
    Tendsto (fun r : ℝ => r * ∑' n, bump b k η r n) (𝓝[>] 0)
      (𝓝 (M * (moment k k * (η^2 - 1/(4*(2*(k:ℝ)+3)))))) := by
  rw [← centered]
  have H := ((moments h (k+1) k).sub (moments h (k+2) k)).add
    ((moments h k k).const_mul (η^2-1/4))
  rw [show M * (moment k (k+1) - moment k (k+2) + (η^2-1/4) * moment k k) =
    (M * moment k (k+1) - M * moment k (k+2)) + (η^2-1/4) * (M * moment k k) by ring]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have s₁ := test_summable h hr (k+1) k
  have s₂ := test_summable h hr (k+2) k
  rw [bump_id,(s₁.sub s₂).tsum_add ((test_summable h hr k k).mul_left (η^2-1/4)),
    s₁.tsum_sub s₂,tsum_mul_left]
  ring

lemma local_order (hη : 0 < η) (hc : C < M) :
    ∃ k : ℕ, C * η^2 * (1 * moment k k) <
      M * (moment k k * (η^2 - 1/(4*(2*(k:ℝ)+3)))) := by
  have hp : 0 < (M-C)*η^2 := mul_pos (sub_pos.mpr hc) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (M/((M-C)*η^2))
  have hh : M/(4*(2*(k:ℝ)+3)) < (M-C)*η^2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hit := (div_lt_iff₀ hp).mp hk
    linarith [mul_pos (show (0:ℝ) < 7*k+12 by positivity) hp]
  refine ⟨k,?_⟩
  have hv := mul_lt_mul_of_pos_right hh (moment_laws k k).1
  rw [div_eq_mul_one_div M] at hv
  linarith only [hv]

#print axioms bump_mass
end AegisOmega.TwistEdge
