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

import Mathlib

/-!
# AEGIS Ω: ζ has no real zero in (0, 1)

Mathlib only. For `0 < re s`, `s ≠ 1`,
`ζ(s) − 1/(s−1) = Σₙ ((n+1)^{−s} − ∫_{n+1}^{n+2} x^{−s} dx)`.
For real `σ ∈ (0,1)` every term is at most `(n+1)^{−σ} − (n+2)^{−σ}`, so
`re ζ(σ) ≤ 1 + 1/(σ−1) = σ/(σ−1) < 0`.

This is the input that lets a one-sided Landau argument for ζ alone skip the
quadratic-twist selection of the MBR route. `cpow_short` is the AEGIS lemma of
`AegisDiscreteV1` (Mathlib only), copied; `halfplane_minus_one` is the VRDP lemma,
specialised to θ = 0. Not RH.
-/

set_option autoImplicit false
noncomputable section

namespace AegisOmega.ZetaReal

open Complex Filter Finset
open scoped Topology

lemma cpow_short {a x σ M : ℝ} {z : ℂ} (ha : 1 ≤ a) (hx : a ≤ x) (hx' : x ≤ a+1)
    (hσ : 0 < σ) (hz : σ ≤ z.re) (hM : ‖z‖ ≤ M) :
    ‖(x:ℂ)^(-z) - (a:ℂ)^(-z)‖ ≤ M * a^(-σ-1) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hm := (norm_nonneg z).trans hM
  have hz0 : z ≠ 0 := by intro e; rw [e,zero_re] at hz; linarith
  have hd (y : ℝ) (hy : y ∈ Set.Icc a x) :
      HasDerivWithinAt (fun t : ℝ => (t:ℂ)^(-z)) ((-z)*(y:ℂ)^(-z-1)) (Set.Icc a x) y :=
    (hasDerivAt_ofReal_cpow_const (ha'.trans_le hy.1).ne' (neg_ne_zero.mpr hz0)).hasDerivWithinAt
  have hb (y : ℝ) (hy : y ∈ Set.Ico a x) : ‖-z*(y:ℂ)^(-z-1)‖ ≤ M*a^(-σ-1) := by
    rw [norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos (ha'.trans_le hy.1),sub_re,neg_re,one_re]
    exact mul_le_mul hM ((Real.rpow_le_rpow_of_exponent_le (ha.trans hy.1)
      (show -z.re-1 ≤ -σ-1 by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos ha' hy.1 (by linarith)))
      (Real.rpow_nonneg (ha'.trans_le hy.1).le _) hm
  exact (norm_image_sub_le_of_norm_deriv_le_segment' hd hb x ⟨hx,le_rfl⟩).trans
    (mul_le_of_le_one_right (by positivity) (by linarith))

/-- `(n+1)^{−s} − ∫_{n+1}^{n+2} x^{−s} dx`, in closed form (valid for `s ≠ 1`). -/
def u (n : ℕ) (s : ℂ) : ℂ :=
  (((n:ℝ)+1 : ℝ) : ℂ)^(-s) - ((((n:ℝ)+2 : ℝ) : ℂ)^(1-s) - (((n:ℝ)+1 : ℝ) : ℂ)^(1-s)) / (1-s)

lemma u_eq_integral (n : ℕ) {s : ℂ} (hs : s ≠ 1) :
    u n s = ∫ x : ℝ in ((n:ℝ)+1)..((n:ℝ)+2), ((((n:ℝ)+1 : ℝ) : ℂ)^(-s) - (x:ℂ)^(-s)) := by
  have hpos : (0:ℝ) ∉ Set.uIcc ((n:ℝ)+1) ((n:ℝ)+2) := by
    rw [Set.uIcc_of_le (by linarith)]
    intro h; have := h.1; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hr : -s ≠ -1 := fun h => hs (neg_inj.mp h)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_cpow (Or.inr hpos)),
    integral_cpow (Or.inr ⟨hr, hpos⟩), intervalIntegral.integral_const]
  have h1 : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  simp only [u, show -s + 1 = 1 - s by ring]
  rw [show ((n:ℝ)+2 - ((n:ℝ)+1)) = 1 by ring, one_smul]

lemma u_bound (n : ℕ) {σ M : ℝ} {s : ℂ} (hs : s ≠ 1) (hσ : 0 < σ) (hz : σ ≤ s.re)
    (hM : ‖s‖ ≤ M) : ‖u n s‖ ≤ M * ((n:ℝ)+1)^(-σ-1) := by
  rw [u_eq_integral n hs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (n:ℝ)+1) (b := (n:ℝ)+2) (C := M * ((n:ℝ)+1)^(-σ-1))
    (f := fun x : ℝ => ((((n:ℝ)+1 : ℝ) : ℂ)^(-s) - (x:ℂ)^(-s))) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      rw [norm_sub_rev]
      exact cpow_short (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) hx.1.le
        (by linarith [hx.2]) hσ hz hM)
  rwa [show |(n:ℝ)+2 - ((n:ℝ)+1)| = 1 by norm_num, mul_one] at h

lemma u_differentiableOn (n : ℕ) : DifferentiableOn ℂ (u n) {s | s ≠ 1} := by
  intro s hs
  have hs' : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h1 : ((((n:ℝ)+1 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
  have h2 : ((((n:ℝ)+2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (show (n:ℝ)+2 ≠ 0 by positivity)
  apply DifferentiableAt.differentiableWithinAt
  unfold u
  refine (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub ?_
  refine DifferentiableAt.div ?_ (differentiableAt_const _ |>.sub differentiableAt_id) hs'
  exact ((differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl h2)).sub
    ((differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl h1))

lemma summable_bound (σ M : ℝ) (hσ : 0 < σ) :
    Summable (fun n : ℕ => M * ((n:ℝ)+1)^(-σ-1)) := by
  refine Summable.mul_left M ?_
  have h := (Real.summable_nat_rpow (p := -σ-1)).mpr (by linarith)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h'

/-- On `re s > 1` the series sums to `ζ(s) − 1/(s−1)`. -/
lemma hasSum_u {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => u n s) (riemannZeta s - 1/(s-1)) := by
  have hs1 : s ≠ 1 := by intro e; rw [e, one_re] at hs; exact lt_irrefl _ hs
  have hsum : Summable (fun n => u n s) :=
    (summable_bound s.re ‖s‖ (by linarith)).of_norm_bounded
      (fun n => u_bound n hs1 (by linarith) le_rfl le_rfl)
  rw [hsum.hasSum_iff_tendsto_nat]
  -- partial sums
  have hpart (N : ℕ) : ∑ i ∈ range N, u i s =
      (∑ i ∈ range N, (((i:ℝ)+1 : ℝ) : ℂ)^(-s)) -
        ((((N:ℝ)+1 : ℝ) : ℂ)^(1-s) - 1) / (1-s) := by
    have ht := Finset.sum_range_sub (fun i : ℕ => (((i:ℝ)+1 : ℝ) : ℂ)^(1-s)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, ofReal_one, one_cpow] at ht
    rw [← ht, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [u]
    congr 3
    push_cast; ring
  simp_rw [hpart]
  have hz : Tendsto (fun N : ℕ => ∑ i ∈ range N, (((i:ℝ)+1 : ℝ) : ℂ)^(-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n:ℂ)+1)^s) := by
      have := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
      simpa [Nat.cast_add, Nat.cast_one] using this
    have := hs'.hasSum.tendsto_sum_nat
    refine this.congr fun N => Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.cpow_neg, one_div]; push_cast; ring_nf
  have hp : Tendsto (fun N : ℕ => (((N:ℝ)+1 : ℝ) : ℂ)^(1-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hre : (1 - s).re = -(s.re - 1) := by simp
    have hf : (fun N : ℕ => ‖(((N:ℝ)+1 : ℝ) : ℂ)^(1-s)‖) =
        fun N : ℕ => ((N:ℝ)+1)^(-(s.re-1)) := by
      funext N; rw [norm_cpow_eq_rpow_re_of_pos (by positivity), hre]
    rw [hf]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim := hz.sub ((hp.sub_const 1).div_const (1-s))
  convert hlim using 2
  have h1 : (1:ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp
  ring

lemma halfplane_minus_one {θ : ℝ} (hθ1 : θ < 1) : IsPreconnected ({z : ℂ | θ < z.re} \ {1}) := by
  have hA : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hB : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | 0 < z.im}) :=
    ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | z.im < 0}) :=
    ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hD : IsPreconnected ({z : ℂ | θ < z.re} ∩ {z | z.re < 1}) :=
    ((convex_halfSpace_re_gt θ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have m1 : (⟨2, 1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} := show (1 : ℝ) < 2 by norm_num
  have m2 : (⟨2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
    ⟨show θ < 2 by linarith, show (0 : ℝ) < 1 by norm_num⟩
  have m3 : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} := show (1 : ℝ) < 2 by norm_num
  have m4 : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | z.im < 0} :=
    ⟨show θ < 2 by linarith, show (-1 : ℝ) < 0 by norm_num⟩
  have m5 : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
    ⟨show θ < (θ + 1) / 2 by linarith, show (0 : ℝ) < 1 by norm_num⟩
  have m6 : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ {z : ℂ | θ < z.re} ∩ {z | z.re < 1} :=
    ⟨show θ < (θ + 1) / 2 by linarith, show (θ + 1) / 2 < 1 by linarith⟩
  have hAB := hA.union _ m1 m2 hB
  have m3' : (⟨2, -1⟩ : ℂ) ∈ {z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im} :=
    Or.inl m3
  have hABC := hAB.union _ m3' m4 hC
  have m5' : (⟨(θ + 1) / 2, 1⟩ : ℂ) ∈ ({z : ℂ | 1 < z.re} ∪ {z : ℂ | θ < z.re} ∩ {z | 0 < z.im}) ∪
      {z : ℂ | θ < z.re} ∩ {z | z.im < 0} := Or.inl (Or.inr m5)
  have hABCD := hABC.union' ⟨_, m5', m6⟩ hD
  convert hABCD using 1
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union,
    Set.mem_inter_iff]
  constructor
  · rintro ⟨hz, hz1⟩
    rcases lt_trichotomy z.im 0 with h | h | h
    · left; right; exact ⟨hz, h⟩
    · rcases lt_or_gt_of_ne (show z.re ≠ 1 from fun hr => hz1 (Complex.ext (by simpa using hr)
        (by simpa using h))) with h' | h'
      · right; exact ⟨hz, h'⟩
      · left; left; left; exact h'
    · left; left; right; exact ⟨hz, h⟩
  · rintro (((h | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact ⟨by linarith, fun e => by rw [e] at h; simp at h⟩
    · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩
    · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩
    · exact ⟨h, fun e => by rw [e] at h'; simp at h'⟩

/-- The domain `{0 < re s} \ {1}`. -/
def U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}

lemma U_open : IsOpen U :=
  (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton

/-- The series is holomorphic on `U`. -/
lemma tsum_differentiableOn : DifferentiableOn ℂ (fun s => ∑' n, u n s) U := by
  intro z hz
  obtain ⟨hz0, hz1⟩ := hz
  change 0 < z.re at hz0
  have hz1' : z ≠ 1 := hz1
  have hd : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1')
  set r := min (z.re/2) ‖z - 1‖ with hr
  have hr0 : 0 < r := lt_min (by linarith) hd
  have hball : DifferentiableOn ℂ (fun s => ∑' n, u n s) (Metric.ball z r) := by
    refine differentiableOn_tsum_of_summable_norm (summable_bound (z.re/2) (‖z‖ + r)
      (by linarith)) (fun n => (u_differentiableOn n).mono ?_) Metric.isOpen_ball ?_
    · intro w hw e
      have : dist w z < ‖z - 1‖ := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
      rw [e, dist_comm, dist_eq] at this; exact lt_irrefl _ this
    · intro n w hw
      have hwz : ‖w - z‖ < r := by rw [← dist_eq]; exact Metric.mem_ball.mp hw
      have hw1 : w ≠ 1 := by
        intro e; rw [e] at hwz
        have : ‖z - 1‖ < ‖z - 1‖ := by
          rw [norm_sub_rev] at hwz; exact hwz.trans_le (min_le_right _ _)
        exact lt_irrefl _ this
      have hre : z.re/2 ≤ w.re := by
        have h1 := abs_re_le_norm (w - z)
        rw [sub_re] at h1
        have h2 : r ≤ z.re/2 := min_le_left _ _
        linarith [abs_le.mp h1 |>.1, hwz]
      have hnorm : ‖w‖ ≤ ‖z‖ + r := by
        have := norm_le_insert' w z
        linarith [norm_sub_rev w z]
      exact u_bound n hw1 (by linarith) hre hnorm
  exact (hball.differentiableAt (Metric.ball_mem_nhds z hr0)).differentiableWithinAt

/-- `ζ(s) − 1/(s−1)` equals the series on `U`. -/
theorem zeta_sub_eq_tsum {s : ℂ} (hs : s ∈ U) :
    riemannZeta s - 1/(s-1) = ∑' n, u n s := by
  have hG : DifferentiableOn ℂ (fun s => riemannZeta s - 1/(s-1)) U := by
    intro z hz
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const _).div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hpre : IsPreconnected U := halfplane_minus_one (θ := 0) (by norm_num)
  have h2 : (2:ℂ) ∈ U := ⟨show (0:ℝ) < (2:ℂ).re by norm_num, by norm_num⟩
  have heq : (fun s => riemannZeta s - 1/(s-1)) =ᶠ[𝓝 (2:ℂ)] (fun s => ∑' n, u n s) := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
    exact (hasSum_u hz).tsum_eq.symm
  exact (hG.analyticOnNhd U_open).eqOn_of_preconnected_of_eventuallyEq
    (tsum_differentiableOn.analyticOnNhd U_open) hpre h2 heq hs

/-- The real terms. -/
lemma u_ofReal (n : ℕ) (σ : ℝ) :
    u n σ = ((((n:ℝ)+1)^(-σ) - (((n:ℝ)+2)^(1-σ) - ((n:ℝ)+1)^(1-σ)) / (1-σ) : ℝ) : ℂ) := by
  simp only [u]
  rw [ofReal_sub, ofReal_div, ofReal_sub,
    ofReal_cpow (x := (n:ℝ)+1) (by positivity) (-σ),
    ofReal_cpow (x := (n:ℝ)+2) (by positivity) (1-σ),
    ofReal_cpow (x := (n:ℝ)+1) (by positivity) (1-σ)]
  push_cast; ring

lemma real_term_le (n : ℕ) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    ((n:ℝ)+1)^(-σ) - (((n:ℝ)+2)^(1-σ) - ((n:ℝ)+1)^(1-σ)) / (1-σ) ≤
      ((n:ℝ)+1)^(-σ) - ((n:ℝ)+2)^(-σ) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hI : ∫ x : ℝ in ((n:ℝ)+1)..((n:ℝ)+2), x^(-σ) =
      (((n:ℝ)+2)^(1-σ) - ((n:ℝ)+1)^(1-σ)) / (1-σ) := by
    rw [integral_rpow (Or.inl (by linarith))]
    rw [show -σ + 1 = 1 - σ by ring]
  have hlow : ∫ x : ℝ in ((n:ℝ)+1)..((n:ℝ)+2), ((n:ℝ)+2)^(-σ) ≤
      ∫ x : ℝ in ((n:ℝ)+1)..((n:ℝ)+2), x^(-σ) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)) ?_
    intro x hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show (n:ℝ)+2 - ((n:ℝ)+1) = 1 by ring, one_mul, hI] at hlow
  linarith

lemma hasSum_telescope {σ : ℝ} (h0 : 0 < σ) :
    HasSum (fun n : ℕ => ((n:ℝ)+1)^(-σ) - ((n:ℝ)+2)^(-σ)) 1 := by
  have hnn (i : ℕ) : 0 ≤ ((i:ℝ)+1)^(-σ) - ((i:ℝ)+2)^(-σ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have ht (N : ℕ) : ∑ i ∈ range N, (((i:ℝ)+1)^(-σ) - ((i:ℝ)+2)^(-σ)) =
      1 - ((N:ℝ)+1)^(-σ) := by
    have := Finset.sum_range_sub (fun i : ℕ => -((i:ℝ)+1)^(-σ)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, Real.one_rpow] at this
    rw [show (1:ℝ) - ((N:ℝ)+1)^(-σ) = -((N:ℝ)+1)^(-σ) - -1 by ring, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring_nf
  simp_rw [ht]
  have hp := (tendsto_rpow_neg_atTop h0).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hp

/-- For real `σ ∈ (0,1)`, `re ζ(σ) ≤ σ/(σ−1)`. -/
theorem riemannZeta_re_le {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re ≤ σ / (σ - 1) := by
  have hσ1 : (σ:ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have hU : (σ:ℂ) ∈ U := ⟨show (0:ℝ) < (σ:ℂ).re by simpa using h0, hσ1⟩
  have he := zeta_sub_eq_tsum hU
  have hsum : Summable (fun n => u n σ) :=
    (summable_bound σ ‖(σ:ℂ)‖ h0).of_norm_bounded
      (fun n => u_bound n hσ1 h0 (by simp) le_rfl)
  have hre := hsum.hasSum.mapL Complex.reCLM
  simp only [Complex.reCLM_apply] at hre
  have hle : (∑' n, u n σ).re ≤ 1 := by
    refine hasSum_le (fun n => ?_) hre (hasSum_telescope h0)
    rw [u_ofReal, ofReal_re]
    exact real_term_le n h0 h1
  have hz : (riemannZeta σ).re = (∑' n, u n σ).re + 1/(σ-1) := by
    rw [← he]
    have : ((1:ℂ)/((σ:ℂ)-1)) = ((1/(σ-1) : ℝ) : ℂ) := by push_cast; ring
    rw [sub_re, this, ofReal_re]; ring
  have hden : σ - 1 ≠ 0 := by linarith
  have : (1:ℝ) + 1/(σ-1) = σ/(σ-1) := by field_simp; ring
  linarith

/-- ζ has no real zero in `(0, 1)`. -/
theorem riemannZeta_ofReal_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta σ ≠ 0 := by
  intro h
  have hle := riemannZeta_re_le h0 h1
  rw [h, zero_re] at hle
  have : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith)
  linarith

end AegisOmega.ZetaReal

#print axioms AegisOmega.ZetaReal.zeta_sub_eq_tsum
#print axioms AegisOmega.ZetaReal.riemannZeta_re_le
#print axioms AegisOmega.ZetaReal.riemannZeta_ofReal_ne_zero
