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

/- Q20. Uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
Modified by AEGIS on 2026-12-27. See the local attribution notices below. -/
module

public import FormalConjecturesUtil.AegisQ20.Lib.Analytic.PrimeNumberTheorem.Tauberian
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import FormalConjecturesUtil.AegisQ20.New.Reduction.Zeros.PrimeNumberTheorem
public import FormalConjecturesUtil.AegisQ20.AegisTwoScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisChordV1

@[expose] public section

/-! # A signed secondary endpoint at the actual ratio of the two sets of places. -/

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
The normalized integral calculation adapts New.norm_taylorCoeff_transform_sub_le
from lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean.
-/

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
Adapted from Levent Alpöge's proof, Anthropic readable edition,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Data/Existence.lean (prime scales, fields and assembly)
and grh/src/New/Reduction/PrimeSums.lean (cardinality of the class of 1).
From AegisSplitAssemblyV1 at 8db0e426. Further change: choose the secondary cutoff independently.
Previous changes for AEGIS: separate the dimension of the prime windows from the
sparse-place construction and keep the cardinality bound before rounding.
-/
/- AEGIS 26 December 2026. Use Q20 full SparseScale and the unchanged NearPairs. -/

/- AEGIS 26 December 2026. Use Q20 full SparseScale and the unchanged NearPairs. -/

/- AEGIS Q20. Uses the Annular construction and Radix packing, and
the arithmetic of Alpöge et al. in the Anthropic PBC edition
(lsernau/grh-lean, 72fead10, Apache-2.0). -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
/-! # One fixed disk instead of a growing zero-free strip -/
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology New
open scoped Nat Real
namespace AegisOmega.Contact

def gamma (H : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  (H ^ (k+1) / k !) * (v^k * rexp (-H*v))

lemma mass {H : ℝ} (hH : 0 < H) (k : ℕ) :
    IntegrableOn (gamma H k) (Ioi 0) ∧
      ∫ v in Ioi (0:ℝ), gamma H k v = 1 := by
  obtain ⟨hi,hm⟩ := integrableOn_and_integral_pow_mul_exp_neg_mul hH k
  refine ⟨hi.const_mul _,?_⟩
  unfold gamma
  rw [integral_const_mul,hm]
  field

lemma moment {R : ℝ → ℝ} {C : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (hb : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (ht : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {H : ℝ} (hH : 1 < H) (k : ℕ) :
    IntegrableOn (fun v => gamma H k v * R v) (Ioi 0) ∧
    ‖(-H)^k * H / k ! * iteratedDeriv k Φ (1+H)‖ =
      |∫ v in Ioi (0:ℝ), gamma H k v * R v| := by
  have hH_re : 2 < (1 + H : ℂ).re := by simpa using (by linarith : 2 < 1 + H)
  obtain ⟨hi, hd⟩ := iteratedDeriv_transform hR hb ht k (1+H) hH_re
  have hr (v : ℝ) : (-v)^k * R v * cexp ((1 - (1 + H)) * v) =
      (-1) ^ k * (v ^ k * rexp (-H * v) * R v : ℝ) := by
    push_cast
    ring_nf
  simp only [hr] at hi hd
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at hi
  unfold gamma
  simp only [mul_assoc (H ^ (k+1) / (k !:ℝ))]
  constructor
  · have hir : IntegrableOn (fun v : ℝ => v ^ k * rexp (-H * v) * R v) (Ioi 0) := by
      unfold IntegrableOn
      exact_mod_cast hi.re
    exact hir.const_mul _
  · have hp : ((-H) ^ k * (-1) ^ k : ℂ) = H ^ k := by simp [← mul_pow]
    have hsg (z : ℂ) : (-H) ^ k * H / k ! * ((-1) ^ k * z) = H ^ (k + 1) / k ! * z := by
      linear_combination (H / k ! * z) * hp
    rw [hd, integral_const_mul, integral_complex_ofReal, hsg, integral_const_mul]
    norm_cast

lemma disk {F : ℂ → ℂ} (ha : ∀ z : ℂ, 1 ≤ z.re → AnalyticAt ℂ F z) :
    ∃ η M : ℝ, 0 < η ∧ η ≤ 4 ∧ 0 ≤ M ∧
    ∀ z ∈ closedBall (1 + (4:ℝ) : ℂ) (4 + η), DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ M := by
  let c := (1 + (4:ℝ) : ℂ)
  have hc : closedBall c 4 ⊆ {z | AnalyticAt ℂ F z} := by
    intro z hz
    apply ha
    have hh := one_sub_le_re_and_norm_le_of_mem_closedBall (H:=4) (η:=0) (by norm_num)
      (by simpa [c] using hz : z ∈ closedBall (1+(4:ℝ):ℂ) (4+0))
    simpa using hh.1
  obtain ⟨δ,hδ,hu⟩ := (isCompact_closedBall c 4).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ F) hc
  rw [cthickening_closedBall hδ.le (by norm_num)] at hu
  let η := min δ 4
  have hp : 0 < η := lt_min hδ (by norm_num)
  have hs : ∀ z ∈ closedBall c (4 + η), AnalyticAt ℂ F z :=
    fun z hz => hu (closedBall_subset_closedBall (by linarith only [show η ≤ δ from min_le_left _ _]) hz)
  obtain ⟨M,hM⟩ := (isCompact_closedBall c (4 + η)).exists_bound_of_continuousOn
    (f:=F) (fun z hz => (hs z hz).continuousAt.continuousWithinAt)
  refine ⟨η,M,hp,min_le_right _ _,(norm_nonneg _).trans (hM c (mem_closedBall_self (by positivity))),?_⟩
  exact fun z hz => ⟨(hs z hz).differentiableAt,hM z hz⟩

end AegisOmega.Contact
end
end

section
/-! # Exponentially small normalized moments of the actual signed prime remainder -/
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology New
open scoped Nat Real
namespace AegisOmega.Contact

structure Decay (R : ℝ → ℝ) (C a : ℝ) : Prop where
  cn : 0 ≤ C
  ap : 0 < a
  growth : ∀ v, 0 ≤ v → |R v| ≤ C * rexp v
  integrable : ∀ k : ℕ, IntegrableOn (fun v => gamma 4 k v * R v) (Ioi 0)
  small : ∀ k : ℕ, |∫ v in Ioi (0:ℝ), gamma 4 k v * R v| ≤
    C * rexp (-(a * ((k:ℝ)+1)))

theorem decay_of_contact {R : ℝ → ℝ} {C : ℝ} {F : ℂ → ℂ}
    (hR : Measurable R)
    (hb : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (ht : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    (ha : ∀ z : ℂ, 1 ≤ z.re → AnalyticAt ℂ F z) :
    ∃ B a : ℝ, Decay R B a := by
  have he (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← ht s hs, dslope_of_ne _ hne, slope_def_field]
  obtain ⟨η,M,hη,hu,hm,hh⟩ := disk ha
  let B := max |C| (4 * M * 4 / η)
  have hC : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨B,η/(2*4),hC,by positivity,?_,?_,?_⟩
  · intro v hv
    exact (hb v hv).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self C).trans (le_max_left _ _)) (Real.exp_pos v).le)
  · intro k
    exact (moment hR hb he (H:=4) (by norm_num) k).1
  · intro k
    rw [← (moment hR hb he (H:=4) (by norm_num) k).2,mul_comm (η/(2*4))]
    exact (norm_taylorCoeff_dslope_le hη hu hh k).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

def signal (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q] (v : ℝ) :=
  primeRemainder d q (rexp v)

theorem signal_decay {d q : ℕ} [Fact d.Prime] [NeZero q] (hd : d ≠ 2) (hc : q.Coprime d) :
    ∃ C a : ℝ, Decay (signal d q) C a := by
  let F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s
  apply decay_of_contact (F:=F) (C:=|(logDerivMean d q 1).re|+5)
  · fun_prop [signal, primeRemainder, lambdaKSum]
  · exact fun v hv => abs_primeRemainder_exp_le d q hv
  · intro s hs
    simp [F,signal,integral_primeRemainder hd hc hs,ofReal_re_logDerivMean_one hd hc]
  · intro z hz
    exact (analyticAt_logDerivMean_of_one_le_re d q hz).div analyticAt_id
      (ne_zero_of_re_pos (by linarith))

end AegisOmega.Contact
end
end

section
/-! # Explicit exponential majorants on both tails of the positive averaging kernel -/
noncomputable section
namespace AegisOmega.Contact
open Real MeasureTheory Set
open scoped Nat

lemma gamma_nonneg {H v : ℝ} (hh : 0 ≤ H) (hv : 0 ≤ v) (k : ℕ) : 0 ≤ gamma H k v := by
  unfold gamma
  positivity

lemma left_ratio (k : ℕ) (v : ℝ) :
    gamma 4 k v * exp v = exp (5*v - ((k:ℝ)+1)*log 2) * gamma 8 k v := by
  rw [exp_sub,show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by norm_cast,
    ← Real.log_pow,Real.exp_log (by positivity)]
  unfold gamma
  rw [show (8:ℝ) = 2*4 by norm_num,mul_pow]
  have hd : exp (5*v) * exp (-(2*4)*v) = exp (-4*v) * exp v := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  field_simp
  ring_nf at hd ⊢
  linear_combination -(v^k) * hd

lemma right_ratio (k : ℕ) (v : ℝ) :
    gamma 4 k v * exp v = exp (((k:ℝ)+1)*log 2 - v) * gamma 2 k v := by
  rw [exp_sub,show (k:ℝ)+1 = ((k+1:ℕ):ℝ) by norm_cast,
    ← Real.log_pow,Real.exp_log (by positivity)]
  unfold gamma
  rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
  have hd : exp (-(2*2)*v) * exp v * exp v = exp (-2*v) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  field_simp
  ring_nf at hd ⊢
  linear_combination (v^k) * hd

lemma outside {k : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (h : v ∉ Icc (((k:ℝ)+1)/32) (2*((k:ℝ)+1))) :
    gamma 4 k v * exp v ≤ exp (-(((k:ℝ)+1)/4)) * (gamma 8 k v + gamma 2 k v) := by
  have h8 := gamma_nonneg (H:=8) (by norm_num) hv k
  have h2 := gamma_nonneg (H:=2) (by norm_num) hv k
  have hk : 0 ≤ (k:ℝ)+1 := by positivity
  by_cases hh : v < ((k:ℝ)+1)/32
  · rw [left_ratio]
    exact mul_le_mul (exp_le_exp.mpr (by
      linarith only [hh,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hk,hk]))
      (le_add_of_nonneg_right h2) h8 (exp_pos _).le
  · have hz : 2*((k:ℝ)+1) < v := lt_of_not_ge fun h' => h ⟨le_of_not_gt hh,h'⟩
    rw [right_ratio]
    exact mul_le_mul (exp_le_exp.mpr (by
      linarith only [hz,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk,hk]))
      (le_add_of_nonneg_left h8) h2 (exp_pos _).le

end AegisOmega.Contact
end
end

section
/-! # Simultaneous signed control with one choice of window -/
noncomputable section
namespace AegisOmega.Contact
open Real MeasureTheory Set

variable {R S : ℝ → ℝ} {C D a b : ℝ}

lemma mix_abs {u v x y c d : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hx : |x| ≤ c) (hy : |y| ≤ d) : |u*x - v*y| ≤ c+d := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg x) hu).trans hx)
    ((mul_le_of_le_one_left (abs_nonneg y) hv).trans hy)

lemma Decay.mix (h : Decay R C a) (g : Decay S D b) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    Decay (fun t => u * R t - v * S t) (C+D) (min a b) := by
  refine ⟨add_nonneg h.cn g.cn,lt_min h.ap g.ap,?_,?_,?_⟩
  · intro t ht
    rw [add_mul]
    exact mix_abs hu hv (h.growth t ht) (g.growth t ht)
  · intro k
    simp only [mul_sub, mul_left_comm (gamma 4 k _) u, mul_left_comm (gamma 4 k _) v]
    exact ((h.integrable k).const_mul u).sub ((g.integrable k).const_mul v)
  · intro k
    simp only [mul_sub, mul_left_comm (gamma 4 k _) u, mul_left_comm (gamma 4 k _) v]
    rw [integral_sub ((h.integrable k).const_mul u) ((g.integrable k).const_mul v),
      integral_const_mul,integral_const_mul,add_mul]
    refine mix_abs hu hv ((h.small k).trans ?_) ((g.small k).trans ?_)
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))) h.cn
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))) g.cn

/-- A gap on the entire window contradicts the signed mean. -/
lemma barrier (h : Decay R C a) {k : ℕ} {z : ℝ} (hz : z ≤ 1)
    (hb : ∀ t ∈ Icc (((k:ℝ)+1)/32) (2*((k:ℝ)+1)), z ≤ R t) :
    z ≤ C * exp (-(a*((k:ℝ)+1))) + (1+C)*exp (-(((k:ℝ)+1)/4)) * (1+1) := by
  let M := (1+C)*exp (-(((k:ℝ)+1)/4))
  have hc := h.cn
  have h8 := mass (H:=8) (by norm_num) k
  have h4 := mass (H:=4) (by norm_num) k
  have h2 := mass (H:=2) (by norm_num) k
  have ht (t : ℝ) (ht : 0 < t) :
      z * gamma 4 k t ≤ gamma 4 k t * R t + M * (gamma 8 k t + gamma 2 k t) := by
    have hf := gamma_nonneg (H:=4) (by norm_num) ht.le k
    by_cases hh : t ∈ Icc (((k:ℝ)+1)/32) (2*((k:ℝ)+1))
    · rw [mul_comm z]
      apply le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hb t hh) hf)
      unfold M
      exact mul_nonneg (by positivity) (add_nonneg
        (gamma_nonneg (by norm_num) ht.le k) (gamma_nonneg (by norm_num) ht.le k))
    · have hm : z - R t ≤ (1+C)*exp t := by
        linarith only [hz,one_le_exp ht.le,(neg_le_abs (R t)).trans (h.growth t ht.le)]
      have h₁ := mul_le_mul_of_nonneg_left hm hf
      have h₂ := mul_le_mul_of_nonneg_left (outside ht.le hh) (by linarith only [hc] : 0 ≤ 1+C)
      unfold M
      linarith only [h₁,h₂]
  have hi := integral_mono_ae (h4.1.const_mul z)
    ((h.integrable k).add ((h8.1.add h2.1).const_mul M))
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht' => ht t ht'))
  simp only [Pi.add_apply] at hi
  have hs : IntegrableOn (fun t => gamma 8 k t + gamma 2 k t) (Ioi 0) := h8.1.add h2.1
  rw [integral_const_mul, h4.2,mul_one,integral_add (h.integrable k)
    (hs.const_mul M),integral_const_mul,integral_add h8.1 h2.1,h8.2,h2.2] at hi
  exact hi.trans (add_le_add ((le_abs_self _).trans (h.small k)) le_rfl)

end AegisOmega.Contact
end
end

section
/-! # A signed secondary window of linear logarithmic length -/
noncomputable section
namespace AegisOmega.Contact
open Real Filter Set New

variable {R S : ℝ → ℝ} {C D a b : ℝ}

lemma select (h : Decay R C a) {y A : ℝ} (hy : C+1 ≤ y) (hA : 64000000 ≤ A)
    (ha : 8 ≤ a*A) :
    ∃ t ∈ Icc (2e6*y) (2*(A+2)*y), R t ≤ exp (-4*y) := by
  let k := ⌈A*y⌉₊
  let K := (k:ℝ)+1
  have hc := h.cn
  have ha' := h.ap
  have hy' : 1 ≤ y := by linarith
  have hp : 0 < y := by linarith
  have hkp : A*y ≤ K := (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hkl : 64000000*y ≤ K := (mul_le_mul_of_nonneg_right hA hp.le).trans hkp
  have hku : K ≤ (A+2)*y := by
    have hz : 0 ≤ A := by linarith
    have hk : (k:ℝ) < A*y+1 := Nat.ceil_lt_add_one (by positivity)
    unfold K
    linarith
  have hka : 8*y ≤ a*K := by
    linarith only [mul_le_mul_of_nonneg_right ha hp.le, mul_le_mul_of_nonneg_left hkp ha'.le]
  have hq : 8*y ≤ K/4 := by linarith only [hkl,hp]
  by_contra! hbad
  have he := barrier h (k:=k) (z:=exp (-4*y)) (exp_le_one_iff.mpr (by linarith)) (by
    intro t ht
    change K/32 ≤ t ∧ t ≤ 2*K at ht
    exact (hbad t ⟨by linarith only [ht.1,hkl], by linarith only [ht.2,hku]⟩).le)
  change exp (-4*y) ≤ C * exp (-(a*K)) + (1+C)*exp (-(K/4)) * (1+1) at he
  have h₁ : exp (-(a*K)) ≤ exp (-8*y) := exp_le_exp.mpr (by linarith only [hka])
  have h₂ : exp (-(K/4)) ≤ exp (-8*y) := exp_le_exp.mpr (by linarith only [hq])
  have hf : 3*C + 2 < exp (4*y) := by linarith only [add_one_le_exp (4*y),hy,hc]
  have ht := mul_lt_mul_of_pos_right hf (exp_pos (-8*y))
  rw [← exp_add,show 4*y + -8*y = -4*y by ring] at ht
  linarith only [ht,he,mul_le_mul_of_nonneg_left h₁ hc,
    mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 1+C)]

theorem common_window (h : Decay R C a) (g : Decay S D b) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y : ℝ in atTop,
      ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
        ∃ t ∈ Icc (2e6*y) (B*y), u*R t - v*S t ≤ exp (-4*y) := by
  let A := max 64000000 (8 / min a b)
  have hA : 64000000 ≤ A := le_max_left _ _
  have ha : 8 ≤ min a b * A := by
    rw [mul_comm,← div_le_iff₀ (lt_min h.ap g.ap)]
    exact le_max_right _ _
  refine ⟨2*(A+2),by linarith only [hA],?_⟩
  filter_upwards [eventually_ge_atTop (C+D+1)] with y hy u v hu hv
  exact select (h.mix g hu hv) hy hA ha

end AegisOmega.Contact
end
end

section
/-! # Rounding to the exact integer used by the arithmetic data -/
noncomputable section
namespace AegisOmega.Contact
open Real Filter Set New

variable {d q : ℕ} [Fact d.Prime] [NeZero q]

lemma floor_error (d : ℕ) [Fact d.Prime] (q : ℕ) [NeZero q]
    {t y : ℝ} (hy : 2 ≤ y) (ht : 2e6*y ≤ t) :
    |primeRemainder d q (⌊exp t⌋₊:ℝ) - signal d q t| ≤ exp (-4*y) := by
  let m := (⌊exp t⌋₊:ℝ)
  have hf : exp t < m+1 := Nat.lt_floor_add_one _
  have hm : m ≤ exp t := Nat.floor_le (exp_pos _).le
  have hu : 26 ≤ exp (t-4*y) := by linarith only [add_one_le_exp (t-4*y),ht,hy]
  have hh := mul_le_mul_of_nonneg_right hu (exp_pos (4*y)).le
  rw [← Real.exp_add,sub_add_cancel] at hh
  have he : 1 ≤ exp (4*y) := one_le_exp (by linarith)
  have h1 : 1 ≤ m := by linarith only [hf,hh,he]
  have h13 : 13 * exp (4*y) ≤ m := by linarith only [hf, hh, he]
  rw [abs_sub_comm]
  apply (abs_primeRemainder_sub_le (d:=d) (q:=q) h1 hm).trans
  have hp : 0 < m := by linarith
  rw [show -4*y = -(4*y) by ring, Real.exp_neg,← mul_div_assoc,
    div_le_iff₀ hp, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hf] : 13 * (exp t - m) ≤ 13)
    (exp_pos _).le).trans h13

theorem linear_window (hd : d ≠ 2) (hc : q.Coprime d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y : ℝ in atTop,
      ∀ r : ℝ, |r| ≤ exp y →
        ∃ t ∈ Icc (2e6*y) (B*y),
          primeRemainder d q (⌊exp t⌋₊:ℝ) - r * primeRemainder d 1 (⌊exp t⌋₊:ℝ)
            ≤ exp (-2*y) := by
  obtain ⟨_,_,h⟩ := signal_decay hd hc
  obtain ⟨_,_,g⟩ := signal_decay hd (Nat.coprime_one_left _)
  obtain ⟨B,hB,hwin⟩ := common_window h g
  refine ⟨B,hB,?_⟩
  filter_upwards [hwin,eventually_ge_atTop (2:ℝ)] with y hw hy r hr
  let u := exp (-y)
  have hu : |u| ≤ 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (by linarith)
  have hv : |r*u| ≤ 1 := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans_eq
      (by rw [← exp_add,add_neg_cancel,exp_zero])
  obtain ⟨t,ht,hts⟩ := hw u (r*u) hu hv
  refine ⟨t,ht,?_⟩
  have he := (le_abs_self _).trans (mix_abs hu hv (floor_error d q hy ht.1)
    (floor_error d 1 hy ht.1))
  have h3 : 3 * exp (-4*y) ≤ u * exp (-2*y) := by
    unfold u
    rw [← exp_add, show -y + -2*y = y + -4*y by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [hy,add_one_le_exp y]) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (show 0 < u from exp_pos _)
  linarith only [he,h3,hts]

end AegisOmega.Contact
end
end

section
/-!
# Locking the actual place ratio before choosing the secondary argument

Adapted from AegisTwoScaleV1. The sparse set is chosen before V. The
principal level and the weight are constructed after V, as required by
log_N_mem. In particular no field of an existing Data structure is reset.
-/
namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

theorem Parameters.PrimeScale.fixed_count_ratio {P : Parameters} {x n : ℕ} {W : ℝ}
    (h_scale : P.PrimeScale n (log x) W) (h_sparse : P.SparseScale (log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ w : ℝ, 0 < w ∧ w ≤ W^6 ∧
      ∀ V : ℝ, 2e6 * log x ≤ V → V ≤ W →
        ∃ D : Data P, D.natX = x ∧ D.natX₁ = ⌊exp V⌋₊ ∧ D.logX₁ ≤ V ∧
          D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
          0 < (#D.bPlaces:ℝ) ∧ (#D.aPlaces:ℝ) = w * #D.bPlaces := by
  have hW_one : 1 ≤ W := h_scale.one_le
  have hW_pos : 0 < W := by linarith
  have hy : 100 ≤ log x := h_scale.hundred_le
  have h_large : 2e6 * log x ≤ W := h_scale.mul_y_le_W
  have hx_pos : (0 : ℝ) < x := by linarith [log_le_self x.cast_nonneg]
  have hW_le : W ≤ exp (log x / 2) :=
    (log_le_iff_le_exp hW_pos).1 (by linarith [log_nonneg hW_one, h_scale.log_W_le])
  -- The same ranks determine the sparse set and the prime level.
  obtain ⟨m, r, s, hm, hr, hm_upper, hr_upper, ⟨e, hm_pow, hs_eq⟩, hr_pow, hs⟩ :=
    exists_isLeast_two_pow_three_pow (y := log x) (by linarith)
  have h_pow : 2 ^ s = m ^ 22 := by rw [hm_pow, hs_eq, pow_mul]
  have h_two_pow : 2 ^ s ≤ W ^ n := h_scale.two_pow_le hs
  have hm_le : m ≤ W ^ n :=
    h_two_pow.trans' (mod_cast (Nat.le_self_pow (by norm_num) m).trans h_pow.ge)
  have hm_lower : exp (log x / 2) ≤ m := hm.1.2
  obtain ⟨T, h_class_T, h_card, h_sparse_T⟩ :=
    h_sparse m r s hm_lower hm_upper hr_upper h_pow hs
  have hA : 0 < (towerDeg s:ℝ) := by unfold towerDeg; positivity
  have hB : 0 < (#T:ℝ) :=
    pos_of_mul_pos_left (hA.trans_le h_card) (by positivity)
  refine ⟨(towerDeg s:ℝ) / #T,div_pos hA hB, (div_le_iff₀ hB).mpr ?_,?_⟩
  · rw [mul_comm]
    exact h_card
  intro V hV hVW
  -- scales and weights
  have hV_one : 1 ≤ V := by linarith
  obtain ⟨b, hb, hb_eq, hL, hlow, hupp⟩ := h_scale.secondary_multiple hs hV_one hVW
  set L : ℝ := log b
  have hL_sq : W ^ 2 ≤ L := (pow_le_pow_right₀ hW_one (by norm_num)).trans hL.1
  have hL_large : 2e8 * W ≤ L := by nlinarith only [hL_sq, h_large, hy]
  have hm_mul : L ≤ m * L := le_mul_of_one_le_left (by linarith) (by linarith)
  have hx_le : x ≤ ⌊exp V⌋₊ := Nat.le_floor ((log_le_iff_le_exp hx_pos).1 (by linarith))
  have hb_ge : ⌊exp V⌋₊ ≤ b :=
    Nat.le_of_dvd (mod_cast (exp_pos L).trans_eq hb_eq) (dvd_of_mul_left_dvd hb.1.1)
  let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp V⌋₊
  have hκ (τ : P.Φ s) : (κ τ : ℝ) ∈ Set.Icc 1 (exp L) := by
    simpa [hb_eq] using ite_mul_div_mem_Icc (mod_cast hx_pos) hx_le hb_ge (τ ∈ T)
  -- primes and level, from windows that start in `[L, 24 m L] ⊆ [W, W ^ (n + 7)]`
  replace h_window (U : ℝ) (h_lower : L ≤ U) (h_upper : U ≤ 24 * m * L) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ log p ∈ Set.Icc U (U + W) := by
    have h_top : 24 * L ≤ W ^ 7 := by
      nlinarith only [hL.2, one_le_pow₀ (n := 6) hW_one, h_large, hy]
    have h_modulus : (P.q₂ s ^ 2 : ℕ) ≤ W ^ (n + 7) :=
      (h_scale.q₂_sq_le hs).trans (pow_le_pow_right₀ hW_one (n.le_add_right 7))
    rw [Parameters.q₂, ← pow_mul] at h_modulus ⊢
    refine h_window _ (by omega) (mod_cast h_modulus) U ⟨by linarith, ?_⟩
    calc U ≤ m * (24 * L) := by linarith
      _ ≤ W ^ (n + 7) := by grw [hm_le, h_top, pow_add]
  have h_classNumber_le : (2 * classNumber P.K + 2) * W ≤ L := by
    grw [h_scale.classNumber_le, ← sq, hL_sq]
  obtain ⟨p₀, p₁, α, h_ne, hp₀, hp₁, h_norm⟩ := P.exists_prime_pair_norm s hW_pos h_classNumber_le
    fun U hU ↦ h_window U (by linarith [hU.1]) (by linarith [hU.2])
  have hg : ∀ i : Fin 2, P.IsPrincipalLevelPrime s L (![p₀, p₁] i) :=
    Fin.forall_fin_two.2 ⟨hp₀, hp₁⟩
  have hm_two : 2 ≤ m := mod_cast (by linarith : (2 : ℝ) ≤ m)
  obtain ⟨N, β, hN, hN_mod, hN_log, hβ⟩ := P.exists_prime_log_mem_Icc_mul_star_eq hm_two
    (by linarith) hL_sq hκ (hp₀.mul_mem_Icc hp₁) (h_scale.q₁_mul_d_le_exp hs hL.1)
    fun U hU ↦ h_window U (hm_mul.trans hU.1) hU.2
  obtain ⟨hx₁_lower, hx₁_upper⟩ := log_floor_exp_mem_Icc (zero_le_one.trans hV_one)
  have h_log_log : log (log ⌊exp V⌋₊) ≤ log W :=
    log_le_log (by linarith only [hV, hx₁_lower, hy]) (hx₁_upper.trans hVW)
  have hr_lower : exp (5 * log x) ≤ r := hr.1.2
  have hcard : (towerDeg s : ℝ) ≤ #T * L :=
    h_card.trans (mul_le_mul_of_nonneg_left hL.1 (by positivity))
  let D : Data P :=
    { m, r, towerExp := s, levelPrime := ![p₀, p₁], N
      natX := x, natX₁ := ⌊exp V⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp V⌋₊, logB := L
      bPlaces := T, piMBar := α, piN := β
      levelPrime_prime i := (hg i).prime
      levelPrime_modEq_one_q₂_sq i := (hg i).modEq_one
      levelPrime_injective := _root_.injective_pair_iff_ne.2 h_ne
      N_modEq_one_q₂_sq := hN_mod, N_prime := hN, log_N_mem := hN_log
      weight := κ
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (zero_le_one.trans hV_one)))
      exp_logB := hb_eq
      constantBound_le := by linarith [h_scale.const_le, log_nonneg hW_one]
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith only [hV, hy, hx₁_lower]
      logX₁_le_logB := by linarith only [hx₁_upper,hVW,hL_large,hW_one]
      log_logX₁_le_log_logB := by linarith only [h_log_log,hlow]
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr_lower, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb.1.1, weight_eq _ := rfl
      placeClass_of_mem_bPlaces := h_class_T
      towerDeg_le_card_bPlaces_mul := hcard
      levelPrime_mem i := by simpa only [hb_eq] using (hg i).mem_Icc
      sparse := h_sparse_T, piMBar_mul_star := h_norm, piN_mul_star := hβ }
  have ha : #D.aPlaces = towerDeg D.towerExp :=
    Parameters.card_placeClass_eq_one_eq_towerDeg (P.q₀.dvd_mul_right (towerDeg D.towerExp))
  refine ⟨D,rfl,rfl,hx₁_upper,hL,hB,?_⟩
  rw [ha]
  exact (div_mul_cancel₀ (towerDeg s:ℝ) hB.ne').symm

end New
end

section
/-! # The secondary argument is selected for the actual difference of place counts -/
noncomputable section
namespace AegisOmega.Contact
open Real Filter Finset Set New

theorem joint_fields (P : Parameters) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x : ℕ in atTop,
      ∀ (W : ℝ) (n : ℕ), B*log x ≤ W →
      P.PrimeScale n (log x) W → P.SparseScale (log x) W →
      (∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
        ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
          p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) →
      ∃ D : Data P, D.x = (x:ℝ) ∧ D.logX₁ ≤ B*log x ∧
        D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧ 0 < (#D.bPlaces:ℝ) ∧
        D.x * (#D.bPlaces * primeRemainder P.d P.q₀ D.x₁ -
          #D.aPlaces * primeRemainder P.d 1 D.x₁) ≤ #D.bPlaces := by
  have hc : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hc
    rw [h] at hw
    norm_num at hw
  obtain ⟨B,hB,hw⟩ := linear_window hd hc
  refine ⟨B,hB,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually hw] with x hsel W n hBW hpn hs hp
  have hy := hpn.hundred_le
  have hW := zero_lt_one.trans_le hpn.one_le
  have hpow : W^6 ≤ exp (log x) := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    push_cast
    linarith only [hpn.log_W_le,hy]
  obtain ⟨w,hw0,hw6,fields⟩ := hpn.fixed_count_ratio hs hp
  obtain ⟨t,⟨ht₁,ht₂⟩,hr⟩ := hsel w ((abs_of_pos hw0).trans_le (hw6.trans hpow))
  obtain ⟨D,hx,hv,hV,hL,hb,ha⟩ := fields t ht₁ (ht₂.trans hBW)
  have hdx : D.x = (x:ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  refine ⟨D,hdx,hV.trans ht₂,hL,hb,?_⟩
  have ht0 : D.x₁ = (⌊exp t⌋₊:ℝ) := D.exp_logX₁.trans (congrArg Nat.cast hv)
  change primeRemainder P.d P.q₀ (⌊exp t⌋₊:ℝ) -
      w * primeRemainder P.d 1 (⌊exp t⌋₊:ℝ) ≤ exp (-2*log x) at hr
  rw [← ht0] at hr
  have hx0 : 0 < D.x := exp_pos _
  have hx' : 0 < (x:ℝ) := hdx ▸ hx0
  have hpay : D.x * exp (-2*log x) ≤ 1 := by
    calc
      _ = exp (log x) * exp (-2*log x) := by rw [exp_log hx',hdx]
      _ ≤ 1 := by rw [← exp_add,exp_le_one_iff]; linarith only [hy]
  have hh := (mul_le_mul_of_nonneg_left hr hx0.le).trans hpay
  rw [ha]
  have hg := mul_le_mul_of_nonneg_left hh hb.le
  linarith only [hg]

end AegisOmega.Contact
end
end

section
/-! A forward chord with only one expensive endpoint. No regularity of the price in x. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter New AegisOmega.Discrete.Lift

variable (d q : ℕ) [Fact d.Prime] [NeZero q]

/-- The cost at the distant endpoint is multiplied by its barycentric weight. -/
theorem forward_step {a x c : ℝ} (ha : 0 < a) (hax : a ≤ x)
    (hc : 0 < c) (hc' : c ≤ 1)
    (h₀ : -(c^2) ≤ primeRemainder d q a)
    (h₁ : primeRemainder d q ((1+c)*x) ≤ c^2) :
    x * primeRemainder d q x ≤
      a * primeRemainder d q a + (density q + 4) * c * (x-a) := by
  let b := (1+c)*x
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hx := ha.trans_le hax
  have hb : x < b := by unfold b; linarith only [mul_pos hc hx]
  have hd : 0 < b-a := sub_pos.mpr (hax.trans_lt hb)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hb.le) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hd.le
  have hone : u+v = 1 := by unfold u v; rw [← add_div]; exact (div_eq_iff hd.ne').mpr (by ring)
  have hav : u*a+v*b = x := by unfold u v; field_simp; ring
  have hvar : v * (b * primeRemainder d q b - a * primeRemainder d q a) ≤
      4 * c * (x-a) := by
    have hhi : b * primeRemainder d q b - a * primeRemainder d q a ≤ 4*x*c^2 := by
      have hbx : b ≤ 2*x := by unfold b; linarith only [mul_le_mul_of_nonneg_right hc' hx.le]
      linarith only [mul_le_mul_of_nonneg_left h₁ (hx.trans hb).le,
        mul_le_mul_of_nonneg_left h₀ ha.le,mul_le_mul_of_nonneg_right hbx (sq_nonneg c),
        mul_le_mul_of_nonneg_right hax (sq_nonneg c),mul_nonneg hx.le (sq_nonneg c)]
    refine (mul_le_mul_of_nonneg_left hhi hv).trans ?_
    calc
      v * (4*x*c^2) = 4*c*(v*(c*x)) := by ring
      _ ≤ 4*c*(v*(b-a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by unfold b;linarith only [hax]) hv) (by positivity)
      _ = _ := by unfold v;rw [div_mul_cancel₀ _ hd.ne']
  have he : (x-a)*(b-x)/x = c*(x-a) := by
    rw [div_eq_iff hx.ne']
    unfold b
    ring
  have hs := signed_chord d q ha hax hb.le hu hv hone hav
  rw [he] at hs
  linarith only [hs,hvar,congrArg (· * (a * primeRemainder d q a)) hone]

theorem forward (hd : d ≠ 2) (hq : q.Coprime d) (B : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ x : ℝ, a ≤ x →
      x * primeRemainder d q x ≤
        a * primeRemainder d q a + (density q + 4) * (1 / (log a)^B) * (x-a) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (eventually_abs_primeRemainder_le hd hq (B*2))
  filter_upwards [eventually_ge_atTop A, eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with a ha ha₀ ht x hx
  let c := 1 / (log a)^B
  have hl : 0 < log a := zero_lt_one.trans_le ht
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht)
  have hb : a ≤ (1+c)*x :=
    hx.trans (le_mul_of_one_le_left (ha₀.le.trans hx) (by linarith))
  apply forward_step d q ha₀ hx hc hc'
  · have hh := (abs_le.mp (hA a ha)).1
    simpa only [c,div_pow, one_pow,← pow_mul] using hh
  · refine ((abs_le.mp (hA _ (ha.trans hb))).2).trans ?_
    unfold c
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hl.le
      (Real.log_le_log ha₀ hb) _)

end AegisOmega.Tower
end
end
