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

public import FormalConjecturesUtil.AegisQ20.AegisLaplaceV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {b : ℕ → ℝ} {M r : ℝ}

def test (b : ℕ → ℝ) (k j : ℕ) (r : ℝ) (n : ℕ) :=
  b n * (w r n)^(k+1) * (1 - w r n)^j

def moment : ℕ → ℕ → ℝ
  | 0,k => 1/((k:ℝ)+1)
  | j+1,k => moment j k - moment j (k+1)

lemma pow_w (r : ℝ) (n k : ℕ) :
    (w r n)^(k+1) = w (((k:ℝ)+1)*r) n := by
  unfold w
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma test_step (b : ℕ → ℝ) (k j : ℕ) (r : ℝ) :
    test b k (j+1) r = fun n => test b k j r n - test b (k+1) j r n := by
  funext n
  simp only [test,pow_succ]
  ring

lemma test_summable (h : Mass b M) (hr : 0 < r) (k j : ℕ) :
    Summable (test b k j r) := by
  induction j generalizing k with
  | zero =>
    refine (h.sum (((k:ℝ)+1)*r) (by positivity)).congr fun n => ?_
    simp only [test,pow_zero,mul_one,pow_w]
  | succ j ih =>
    rw [test_step]
    exact (ih k).sub (ih (k+1))

lemma scl {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x:=c)).mul hh
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact mul_pos hc hr

theorem moments (h : Mass b M) (k j : ℕ) :
    Tendsto (fun r : ℝ => r * ∑' n, test b k j r n)
      (𝓝[>] 0) (𝓝 (M * moment j k)) := by
  induction j generalizing k with
  | zero =>
    have hc : 0 < (k:ℝ)+1 := by positivity
    rw [moment,← mul_div_assoc,mul_one]
    apply ((h.lim.comp (scl hc)).div_const ((k:ℝ)+1)).congr
    intro r
    simp only [Function.comp_apply,test,pow_zero,mul_one,pow_w]
    field_simp
  | succ j ih =>
    rw [moment,mul_sub]
    apply ((ih k).sub (ih (k+1))).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [test_step,(test_summable h hr k j).tsum_sub (test_summable h hr (k+1) j),mul_sub]


lemma moment_laws (j k : ℕ) :
    0 < moment j k ∧ moment j (k+1) =
    moment j k * (((k:ℝ)+1)/(k+j+2)) := by
  induction j generalizing k with
  | zero =>
    constructor
    · rw [moment]
      positivity
    rw [moment,moment]
    push_cast
    field_simp
    ring
  | succ j ih =>
    have ha (t : ℕ) : moment (j+1) t =
        moment j t * (((j:ℝ)+1)/(t+j+2)) := by
      rw [moment,(ih t).2]
      field_simp
      ring
    rw [ha k,ha (k+1),(ih k).2]
    constructor
    · exact mul_pos (ih k).1 (by positivity)
    push_cast
    field_simp
    ring

lemma centered (k : ℕ) (η : ℝ) :
    moment k (k+1) - moment k (k+2) + (η^2-1/4) * moment k k =
      moment k k * (η^2 - 1/(4*(2*(k:ℝ)+3))) := by
  rw [(moment_laws k (k+1)).2,(moment_laws k k).2]
  push_cast
  field_simp
  ring

#print axioms moments
#print axioms centered
end AegisOmega.TwistEdge
