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

public import FormalConjecturesUtil.AegisQ20.AegisTwistPeakV1

@[expose] public section

noncomputable section
open Complex Filter Topology Finset
open scoped ComplexOrder
namespace AegisOmega.TwistEdge
open New AegisOmega.Discrete AegisOmega.Discrete.Lift AegisOmega.SampleGap
variable {d : ℕ} [Fact d.Prime]


variable {q n k : ℕ} [NeZero q] {x β v : ℝ}

/-- Two calls to the very same supporting parabola, with opposite
increments. There is no absolute bound on the first derivative here. -/
lemma midpoint (d q : ℕ) [Fact d.Prime] [NeZero q] (hn : 0 < n) (k : ℕ) :
    (↑n+(k:ℝ)) * (2*volume d q (n+k) - volume d q n - volume d q (n+2*k)) ≤
      2*density q*(k:ℝ)^2 := by
  have ha (i : ℕ) (hi : 0 < i) : -density q ≤ flow d q i := by
    rw [flow,if_neg hi.ne']
    linarith [New.lambdaKResidueClass_nonneg d q i]
  have hh := tangent (density_pos q).le ha (offset d q) (n:=n+k) (by omega)
  have hl := hh n
  have hr := hh (n+2*k)
  push_cast at hl hr
  unfold volume
  linarith only [hl,hr]

lemma small_at_right {F : ℕ → ℝ} (hc : Cap F β)
    (hb : 0 ≤ β) (hβ : β < x) (hv : 0 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, n ≤ t → t ≤ 3*n →
       F t ≤ v * (n:ℝ)^x := by
  obtain ⟨c,hc,h⟩ := hc
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp h
  have hh := (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ),
    hh.eventually_ge_atTop (c*(3:ℝ)^β/v)] with n h₀ hn h₁
  have hn' : 0 < (n:ℝ) := by positivity
  have hu : c*(3:ℝ)^β ≤ (n:ℝ)^(x-β)*v := (div_le_iff₀ hv).mp h₁
  intro t ht hl
  refine (hn₀ t (h₀.trans ht)).trans ?_
  calc
    _ ≤ c * ((3:ℝ)*n)^β := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hl) hb) hc
    _ = c * (3:ℝ)^β * (n:ℝ)^β := by
      rw [Real.mul_rpow (by norm_num) hn'.le,mul_assoc]
    _ ≤ (n:ℝ)^(x-β)*v * (n:ℝ)^β := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = v * (n:ℝ)^x := by
      rw [mul_comm _ v,mul_assoc,← Real.rpow_add hn',sub_add_cancel]

lemma radius (hn : 0 < n) (hx : x ≤ 1) (hk : (k:ℝ) ≤ (n:ℝ)^((1+x)/2)) :
    k ≤ n ∧ (k:ℝ)^2 ≤ (n:ℝ)*(n:ℝ)^x := by
  have hp : 0 < (n:ℝ) := by positivity
  constructor
  · have ht := hk.trans (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n:ℝ) by exact_mod_cast hn) (show (1+x)/2 ≤ 1 by linarith))
    rw [Real.rpow_one] at ht
    exact_mod_cast ht
  refine (pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le,show (1+x)/2 * ((2:ℕ):ℝ) = 1+x by push_cast;ring,
    Real.rpow_add hp,Real.rpow_one]

#print axioms midpoint
#print axioms small_at_right
end AegisOmega.TwistEdge
