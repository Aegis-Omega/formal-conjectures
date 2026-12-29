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

public import FormalConjecturesUtil.AegisQ20.AegisDetectorV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {a b : ℕ → ℝ} {t M C Δ : ℝ}

lemma between (h : 0 < Δ) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-(t*(1+Δ))) < 1/2 ∧ 1/2 < Real.exp (-t) := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : 0 < 1+Δ/2 := by positivity
  have he : Real.exp (-Real.log 2) = 1/2 := by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div]
  refine ⟨Real.log 2/(1+Δ/2),div_pos hp hd,?_⟩
  rw [← he,Real.exp_lt_exp,Real.exp_lt_exp,neg_lt_neg_iff,neg_lt_neg_iff,
    div_mul_eq_mul_div,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor <;> nlinarith [mul_pos hp h]

lemma log_scale (ht : 0 < t) :
    Tendsto (fun X : ℝ => t / Real.log X) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop Real.tendsto_log_atTop,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  exact div_pos ht (Real.log_pos hX)

lemma to_interval {X : ℝ} {n : ℕ} (hx : 1 < X) (ht : 0 < t) (hn : n ≠ 0)
    (h₁ : Real.exp (-(t*(1+Δ))) < w (t / Real.log X) n)
    (h₂ : w (t / Real.log X) n < Real.exp (-t)) :
    X < n ∧ (n:ℝ) < X^(1+Δ) := by
  have hv := Real.log_pos hx
  have hx₀ : 0 < X := lt_trans zero_lt_one hx
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [w,Real.exp_lt_exp,neg_lt_neg_iff,div_mul_eq_mul_div,div_lt_iff₀ hv] at h₁
  rw [w,Real.exp_lt_exp,neg_lt_neg_iff,div_mul_eq_mul_div,lt_div_iff₀ hv] at h₂
  rw [← Real.log_lt_log_iff hx₀ hn₀,← Real.log_lt_log_iff hn₀ (Real.rpow_pos_of_pos hx₀ _),
    Real.log_rpow hx₀]
  rw [mul_assoc] at h₁
  exact ⟨lt_of_mul_lt_mul_left h₂ ht.le,lt_of_mul_lt_mul_left h₁ ht.le⟩

theorem all_windows (ha : Mass a 1) (hb : Mass b M) (hz : b 0 = 0)
    (hc : 0 < C) (hm : C < M) (hΔ : 0 < Δ) :
    ∀ᶠ X : ℝ in atTop, ∃ n : ℕ, X < n ∧ (n:ℝ) < X^(1+Δ) ∧ C*a n < b n := by
  obtain ⟨t,ht,hl,hu⟩ := between hΔ
  have he := extraction ha hb hc hm (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
  filter_upwards [eventually_gt_atTop (1:ℝ),(log_scale ht).eventually he] with X hx he'
  obtain ⟨n,hw,hn⟩ := he'
  have hn₀ : n ≠ 0 := by
    intro heq
    rw [heq,hz] at hn
    exact hn.not_ge (mul_nonneg hc.le (ha.nonneg _))
  rw [lt_min_iff,abs_lt,abs_lt] at hw
  obtain ⟨h₁,h₂⟩ := to_interval (Δ:=Δ) (n:=n) hx ht hn₀ (by linarith) (by linarith)
  exact ⟨n,h₁,h₂,hn⟩

#print axioms all_windows
end AegisOmega.TwistEdge
