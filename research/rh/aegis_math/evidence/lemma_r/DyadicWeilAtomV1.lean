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

import ClassLinkV1

/-!
# The Weil three-point dyadic atom and the dyadic tower

Log coordinates, `d = log 2`, `r = 2^{1/2}`, `q = 2^{-1/2}`, `w0 = r + q`. The Weil atom is the
three-point stencil `(1, -w0, 1)` on dyadic translates,
`watom φ v = φ (v - log 2) + φ (v + log 2) - w0 · φ v`. Its symbol `z + 1/z - w0` vanishes at
`z = 2^{±1/2}`, the two exponential moments of the Weil class, where the stencil
`(-1/4, 1/2, -1/4)` of `DyadicAtomTowerV1` only sees `c = 0`.

* `mom_watom`: `mom c (watom φ) = (2^c + 2^{-c} - w0) · mom c φ`; `watom_test`: for every smooth `φ`
  with `tsupport φ ⊆ [-L, L]`, with no moment hypothesis, `watom φ` is the log-lift of a moment-zero
  repository test of window `L + log 2`.
* `mom_tower`: `mom c (tower N b φ) = (Σ_k b k 2^{c k}) · mom c φ`; `tower_test`: if the symbol of `b`
  vanishes at `c = ±1/2`, the tower of any such `φ` is the log-lift of a moment-zero repository test
  of window `L + N log 2`.
* `tower_eq_watomTower`: under the same two conditions the tower is a tower of Weil atoms, with the
  coefficients `dsumW` (kernel `V n = (r^n - q^n)/(r - q)`), the analogue of `atom_sum` of
  `CvSAtomInversionV1`.

`sh`, `tower`, `mom_tr` and `integrable_tr_mul` repeat `DyadicAtomTowerV1`, and `sum_Icc_eq_range`
repeats `CvSAtomInversionV1`, so that this module imports only `ClassLinkV1` (the R5 import cone).
-/

open MeasureTheory Set Real Finset
open scoped ContDiff

namespace AEGIS.DyadicWeilAtomV1

open AEGIS.MomentKillV1 AEGIS.ClassLinkV1 AEGIS.ExplicitBoundV1
open AEGIS.WeilLogCoordinateIsometryV21 AEGIS.WeilWindowExhaustionV1

/-- Dyadic translate by `k` steps. -/
noncomputable def sh (φ : ℝ → ℂ) (k : ℤ) (v : ℝ) : ℂ := φ (v - (k : ℝ) * log 2)

/-- The dyadic tower on `[-N, N]`. -/
noncomputable def tower (N : ℕ) (b : ℤ → ℂ) (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑ k ∈ Icc (-(N : ℤ)) N, b k * sh φ k v

/-- `Σ_{k ∈ [−N, N]} f k = Σ_{j < 2N+1} f (j − N)` (as in `CvSAtomInversionV1`). -/
theorem sum_Icc_eq_range (N : ℕ) (f : ℤ → ℂ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, f k = ∑ j ∈ range (2 * N + 1), f ((j : ℤ) - N) := by
  refine sum_nbij' (fun k => (k + N).toNat) (fun j => (j : ℤ) - N) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j hj
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    congr 1
    omega

/-- Translation multiplies an exponential moment by `e^{c d}`. -/
theorem mom_tr (φ : ℝ → ℂ) (c d : ℝ) :
    mom c (fun v => φ (v - d)) = ((exp (c * d) : ℝ) : ℂ) * mom c φ := by
  show ∫ v, φ (v - d) * ((exp (c * v) : ℝ) : ℂ) =
    ((exp (c * d) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ)
  have h := integral_sub_right_eq_self (μ := volume)
    (fun w => φ w * ((exp (c * (w + d)) : ℝ) : ℂ)) d
  simp only [sub_add_cancel] at h
  rw [h, ← integral_const_mul]
  congr 1; funext w; rw [mul_add, Real.exp_add, Complex.ofReal_mul]; ring

lemma integrable_tr_mul {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (c d : ℝ) :
    Integrable (fun v => φ (v - d) * ((exp (c * v) : ℝ) : ℂ)) := by
  have h1 : Continuous (fun v => φ (v - d)) := hc.comp (continuous_sub_right d)
  have h2 : HasCompactSupport (fun v => φ (v - d)) := by
    have := hs.comp_homeomorph (Homeomorph.subRight d)
    simpa [Function.comp_def] using this
  have h3 : Continuous (fun v : ℝ => ((exp (c * v) : ℝ) : ℂ)) := by fun_prop
  exact (h1.mul h3).integrable_of_hasCompactSupport h2.mul_right

/-- `r = 2^{1/2}`. -/
noncomputable def r : ℝ := exp (log 2 / 2)
/-- `q = 2^{-1/2}`. -/
noncomputable def q : ℝ := exp (-(log 2 / 2))
/-- `w0 = r + q = 2 cosh (log 2 / 2)`. -/
noncomputable def w0 : ℝ := r + q

lemma rq : r * q = 1 := by unfold r q; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

lemma q_lt_r : q < r := by
  unfold r q
  apply Real.exp_lt_exp.mpr
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

lemma r_sub_q_ne : r - q ≠ 0 := by linarith [q_lt_r]

lemma r_eq : exp ((1 / 2 : ℝ) * log 2) = r := by unfold r; congr 1; ring
lemma q_eq : exp (-(1 / 2 : ℝ) * log 2) = q := by unfold q; congr 1; ring

/-- The Weil three-point atom. -/
noncomputable def watom (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  φ (v - log 2) + φ (v + log 2) - (w0 : ℂ) * φ v

theorem mom_watom {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (c : ℝ) :
    mom c (watom φ) = ((exp (c * log 2) + exp (c * -log 2) - w0 : ℝ) : ℂ) * mom c φ := by
  have i0 : Integrable (fun v => φ v * ((exp (c * v) : ℝ) : ℂ)) := by
    simpa using integrable_tr_mul hc hs c 0
  have i1 := integrable_tr_mul hc hs c (log 2)
  have i2 := integrable_tr_mul hc hs c (-log 2)
  have h1 : ∫ v, φ (v - log 2) * ((exp (c * v) : ℝ) : ℂ) =
      ((exp (c * log 2) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) := mom_tr φ c (log 2)
  have h2 : ∫ v, φ (v - -log 2) * ((exp (c * v) : ℝ) : ℂ) =
      ((exp (c * -log 2) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) := mom_tr φ c (-log 2)
  have e : (fun v => watom φ v * ((exp (c * v) : ℝ) : ℂ)) = fun v =>
      φ (v - log 2) * ((exp (c * v) : ℝ) : ℂ) + φ (v - -log 2) * ((exp (c * v) : ℝ) : ℂ) -
        (w0 : ℂ) * (φ v * ((exp (c * v) : ℝ) : ℂ)) := by
    funext v; simp only [watom, sub_neg_eq_add]; ring
  show ∫ v, watom φ v * ((exp (c * v) : ℝ) : ℂ) =
    ((exp (c * log 2) + exp (c * -log 2) - w0 : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ)
  rw [e, integral_sub, integral_add, integral_const_mul, h1, h2]
  · push_cast
    ring
  all_goals first
    | exact i1
    | exact i2
    | exact i0.const_mul _
    | exact i1.add i2

lemma factor_half : exp ((1 / 2 : ℝ) * log 2) + exp ((1 / 2 : ℝ) * -log 2) - w0 = 0 := by
  unfold w0 r q
  rw [show (1 / 2 : ℝ) * log 2 = log 2 / 2 by ring, show (1 / 2 : ℝ) * -log 2 = -(log 2 / 2) by ring]
  ring

lemma factor_neg_half : exp (-(1 / 2 : ℝ) * log 2) + exp (-(1 / 2 : ℝ) * -log 2) - w0 = 0 := by
  unfold w0 r q
  rw [show -(1 / 2 : ℝ) * log 2 = -(log 2 / 2) by ring, show -(1 / 2 : ℝ) * -log 2 = log 2 / 2 by ring]
  ring

lemma watom_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (watom φ) := by
  unfold watom
  exact ((hφ.comp (contDiff_id.sub contDiff_const)).add
    (hφ.comp (contDiff_id.add contDiff_const))).sub (contDiff_const.mul hφ)

lemma watom_tsupport {φ : ℝ → ℂ} {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    tsupport (watom φ) ⊆ Icc (-(L + log 2)) (L + log 2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have z : ∀ w, w ∉ Icc (-L) L → φ w = 0 := fun w hw => by
    by_contra h0; exact hw (h (subset_tsupport φ h0))
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  by_contra hn
  apply hv
  simp only [Set.mem_Icc, not_and_or, not_le] at hn
  have a1 : φ v = 0 := z v (by simp only [Set.mem_Icc, not_and_or, not_le]; rcases hn with h | h
                                  <;> [left; right] <;> linarith)
  have a2 : φ (v - log 2) = 0 := z _ (by simp only [Set.mem_Icc, not_and_or, not_le]; rcases hn with h | h
                                  <;> [left; right] <;> linarith)
  have a3 : φ (v + log 2) = 0 := z _ (by simp only [Set.mem_Icc, not_and_or, not_le]; rcases hn with h | h
                                  <;> [left; right] <;> linarith)
  simp [watom, a1, a2, a3]

lemma hasCompactSupport_of_tsupport {φ : ℝ → ℂ} {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    HasCompactSupport φ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) h

lemma vanish_of_tsupport {ψ : ℝ → ℂ} {A : ℝ} (hs : tsupport ψ ⊆ Icc (-A) A) :
    ∀ u, |A| + 1 ≤ |u| → ψ u = 0 := by
  intro u hu
  by_contra h0
  have h1 := hs (subset_tsupport ψ h0)
  simp only [Set.mem_Icc] at h1
  have h2 : |u| ≤ |A| := by
    rw [abs_le]
    constructor <;> linarith [le_abs_self A, neg_abs_le A, h1.1, h1.2]
  linarith

/-- **The Weil atom of any profile is a moment-zero test.** No moment hypothesis on `φ`. -/
theorem watom_test (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    ∃ g' : WeilCompactSmoothGV1, logLift g'.1 = watom φ ∧
      WeilMomentConditionsV1 g' ∧ LogWindowContainsV1 g' (L + log 2) := by
  have hψ : ContDiff ℝ ∞ (watom φ) := watom_contDiff hφ
  have hs : tsupport (watom φ) ⊆ Icc (-(L + log 2)) (L + log 2) := watom_tsupport h
  have hR := vanish_of_tsupport hs
  have hc : Continuous φ := hφ.continuous
  have hcs := hasCompactSupport_of_tsupport h
  refine ⟨ofLog (watom φ) hψ hR, logLift_ofLog _ hψ hR, (ofLog_moments _ hψ hR).mpr ⟨?_, ?_⟩,
    (ofLog_window _ hψ hR _).mpr hs⟩
  · rw [mom_watom hc hcs, factor_neg_half]; simp
  · rw [mom_watom hc hcs, factor_half]; simp

/-- For every repository test `g` of window `L` (moments arbitrary), the Weil atom of its log-lift
is a moment-zero repository test of window `L + log 2`. -/
theorem watom_logLift_test (g : WeilCompactSmoothGV1) {L : ℝ} (hw : LogWindowContainsV1 g L) :
    ∃ g' : WeilCompactSmoothGV1, logLift g'.1 = watom (logLift g.1) ∧
      WeilMomentConditionsV1 g' ∧ LogWindowContainsV1 g' (L + log 2) :=
  watom_test (logLift g.1) (logLift_contDiff g) hw

/-! ### Moments and window of the dyadic tower -/

theorem mom_tower {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (N : ℕ) (b : ℤ → ℂ)
    (c : ℝ) :
    mom c (tower N b φ) =
      (∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp (c * ((k : ℝ) * log 2)) : ℝ) : ℂ)) * mom c φ := by
  have e : (fun v => tower N b φ v * ((exp (c * v) : ℝ) : ℂ)) = fun v =>
      ∑ k ∈ Icc (-(N : ℤ)) N, b k * (φ (v - (k : ℝ) * log 2) * ((exp (c * v) : ℝ) : ℂ)) := by
    funext v
    simp only [tower, sh, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  show ∫ v, tower N b φ v * ((exp (c * v) : ℝ) : ℂ) = _
  rw [e, integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have h : ∫ v, φ (v - (k : ℝ) * log 2) * ((exp (c * v) : ℝ) : ℂ) =
        ((exp (c * ((k : ℝ) * log 2)) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) :=
      mom_tr φ c ((k : ℝ) * log 2)
    rw [h]
    unfold mom
    ring
  · intro k _
    exact (integrable_tr_mul hc hs c ((k : ℝ) * log 2)).const_mul _

lemma tower_contDiff {N : ℕ} {b : ℤ → ℂ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (tower N b φ) := by
  unfold tower sh
  exact ContDiff.sum fun k _ => contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const))

lemma tower_tsupport {N : ℕ} {b : ℤ → ℂ} {φ : ℝ → ℂ} {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    tsupport (tower N b φ) ⊆ Icc (-(L + N * log 2)) (L + N * log 2) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have z : ∀ w, w ∉ Icc (-L) L → φ w = 0 := fun w hw => by
    by_contra h0; exact hw (h (subset_tsupport φ h0))
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  by_contra hn
  apply hv
  unfold tower
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : (-(N : ℝ)) ≤ k := by exact_mod_cast hk.1
  have hk2 : (k : ℝ) ≤ N := by exact_mod_cast hk.2
  have m1 := mul_le_mul_of_nonneg_right hk1 hl.le
  have m2 := mul_le_mul_of_nonneg_right hk2 hl.le
  have : φ (v - (k : ℝ) * log 2) = 0 := by
    apply z
    simp only [Set.mem_Icc, not_and_or, not_le] at hn ⊢
    rcases hn with h' | h'
    · left; linarith
    · right; linarith
  simp [sh, this]

/-- **A dyadic tower whose symbol vanishes at `c = ±1/2` is a moment-zero test**, for every profile. -/
theorem tower_test (N : ℕ) (b : ℤ → ℂ)
    (hp : ∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp ((1 / 2) * ((k : ℝ) * log 2)) : ℝ) : ℂ) = 0)
    (hm : ∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp (-(1 / 2) * ((k : ℝ) * log 2)) : ℝ) : ℂ) = 0)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    ∃ g' : WeilCompactSmoothGV1, logLift g'.1 = tower N b φ ∧
      WeilMomentConditionsV1 g' ∧ LogWindowContainsV1 g' (L + N * log 2) := by
  have hψ : ContDiff ℝ ∞ (tower N b φ) := tower_contDiff hφ
  have hs : tsupport (tower N b φ) ⊆ Icc (-(L + N * log 2)) (L + N * log 2) := tower_tsupport h
  have hR := vanish_of_tsupport hs
  have hc : Continuous φ := hφ.continuous
  have hcs := hasCompactSupport_of_tsupport h
  refine ⟨ofLog (tower N b φ) hψ hR, logLift_ofLog _ hψ hR, (ofLog_moments _ hψ hR).mpr ⟨?_, ?_⟩,
    (ofLog_window _ hψ hR _).mpr hs⟩
  · rw [mom_tower hc hcs, hm, zero_mul]
  · rw [mom_tower hc hcs, hp, zero_mul]

/-! ### The tower as a tower of Weil atoms -/

/-- `V n = (r^n - q^n)/(r - q)`: `V 0 = 0`, `V 1 = 1`, `V (n+2) = w0 V (n+1) - V n`. -/
noncomputable def Vr (n : ℕ) : ℝ := (r ^ n - q ^ n) / (r - q)
noncomputable def V (n : ℕ) : ℂ := (Vr n : ℂ)

lemma V_zero : V 0 = 0 := by simp [V, Vr]
lemma V_one : V 1 = 1 := by simp [V, Vr, div_self r_sub_q_ne]

lemma Vr_rec (n : ℕ) : Vr (n + 2) = w0 * Vr (n + 1) - Vr n := by
  unfold Vr w0
  rw [mul_div_assoc', div_sub_div_same]
  congr 1
  linear_combination (-(r ^ n - q ^ n)) * rq

lemma V_rec (n : ℕ) : V (n + 2) = (w0 : ℂ) * V (n + 1) - V n := by
  unfold V; rw [Vr_rec]; push_cast; ring

lemma V_sub {Q j : ℕ} (h : j ≤ Q) :
    V (Q - j) = (((r ^ Q * q ^ j - q ^ Q * r ^ j) / (r - q) : ℝ) : ℂ) := by
  unfold V Vr
  congr 2
  have hr : r ^ Q = r ^ (Q - j) * r ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
  have hq : q ^ Q = q ^ (Q - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel h]
  have h1 : r ^ j * q ^ j = 1 := by rw [← mul_pow, rq, one_pow]
  rw [hr, hq]
  linear_combination (-(r ^ (Q - j) - q ^ (Q - j))) * h1

/-- Coefficients of the Weil-atom tower. -/
noncomputable def dsumW (b : ℕ → ℂ) (p : ℕ) : ℂ := ∑ j ∈ range p, V (p - j) * b j

lemma dsumW_ext (b : ℕ → ℂ) {p m : ℕ} (h : p ≤ m) :
    dsumW b p = ∑ j ∈ range m, V (p - j) * b j := by
  unfold dsumW
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [Nat.sub_eq_zero_of_le hj, V_zero, zero_mul]

theorem dsumW_second (b : ℕ → ℂ) (p : ℕ) :
    dsumW b (p + 2) - (w0 : ℂ) * dsumW b (p + 1) + dsumW b p = b (p + 1) := by
  rw [dsumW_ext b (show p + 1 ≤ p + 2 by omega), dsumW_ext b (show p ≤ p + 2 by omega)]
  unfold dsumW
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, show p + 2 = (p + 1) + 1 by omega,
    sum_range_succ]
  have hz : ∀ j ∈ range (p + 1), V (p + 1 + 1 - j) * b j - (w0 : ℂ) * (V (p + 1 - j) * b j) +
      V (p - j) * b j = 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e1 : p + 1 + 1 - j = (p - j) + 2 := by omega
    have e2 : p + 1 - j = (p - j) + 1 := by omega
    rw [e1, e2, V_rec]
    ring
  rw [sum_eq_zero hz, zero_add]
  have e1 : p + 1 + 1 - (p + 1) = 1 := by omega
  have e2 : p + 1 - (p + 1) = 0 := by omega
  have e3 : p - (p + 1) = 0 := by omega
  rw [e1, e2, e3, V_one, V_zero]
  ring

lemma dsumW_eq_zero (b' : ℕ → ℂ) {Q M : ℕ} (h1 : Q ≤ M) (h2 : M ≤ Q + 1)
    (hr : ∑ j ∈ range M, ((r ^ j : ℝ) : ℂ) * b' j = 0)
    (hq : ∑ j ∈ range M, ((q ^ j : ℝ) : ℂ) * b' j = 0) : dsumW b' Q = 0 := by
  rw [dsumW_ext b' h1]
  have e : ∀ j ∈ range M, V (Q - j) * b' j =
      (((r ^ Q / (r - q)) : ℝ) : ℂ) * (((q ^ j : ℝ) : ℂ) * b' j) -
        (((q ^ Q / (r - q)) : ℝ) : ℂ) * (((r ^ j : ℝ) : ℂ) * b' j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [V_sub (by omega)]
    push_cast
    ring
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← mul_sum, hr, hq]
  ring

/-- Symmetric summation by parts for the stencil `(1, -w, 1)`. -/
theorem shift_sum_w (α E : ℕ → ℂ) (w : ℂ) (M : ℕ) (h0 : α 0 = 0) (h1 : α (M + 1) = 0)
    (h2 : α (M + 2) = 0) :
    ∑ i ∈ range M, α (i + 1) * (E i - w * E (i + 1) + E (i + 2)) =
      ∑ p ∈ range (M + 2), (α (p - 1) - w * α p + α (p + 1)) * E p := by
  have a : ∑ p ∈ range (M + 2), α p * E p = ∑ i ∈ range M, α (i + 1) * E (i + 1) := by
    rw [sum_range_succ, sum_range_succ', h1, h0]
    simp
  have b : ∑ p ∈ range (M + 2), α (p + 1) * E p = ∑ i ∈ range M, α (i + 1) * E i := by
    rw [sum_range_succ, sum_range_succ, h1, h2]
    simp
  have c : ∑ p ∈ range (M + 2), α (p - 1) * E p = ∑ i ∈ range M, α (i + 1) * E (i + 2) := by
    rw [sum_range_succ', sum_range_succ']
    simp [h0]
  have lhs : ∑ i ∈ range M, α (i + 1) * (E i - w * E (i + 1) + E (i + 2)) =
      ∑ i ∈ range M, α (i + 1) * E i - w * ∑ i ∈ range M, α (i + 1) * E (i + 1) +
        ∑ i ∈ range M, α (i + 1) * E (i + 2) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have rhs : ∑ p ∈ range (M + 2), (α (p - 1) - w * α p + α (p + 1)) * E p =
      ∑ p ∈ range (M + 2), α (p - 1) * E p - w * ∑ p ∈ range (M + 2), α p * E p +
        ∑ p ∈ range (M + 2), α (p + 1) * E p := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [lhs, rhs, a, b, c]
  ring

lemma sum_shift (N : ℕ) (b : ℤ → ℂ) (c : ℝ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp (c * ((k : ℝ) * log 2)) : ℝ) : ℂ) =
      ((exp (-(c * ((N : ℝ) * log 2))) : ℝ) : ℂ) *
        ∑ j ∈ range (2 * N + 1), ((exp (c * log 2) ^ j : ℝ) : ℂ) * b ((j : ℤ) - N) := by
  rw [sum_Icc_eq_range, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : exp (c * (((((j : ℤ) - (N : ℤ) : ℤ)) : ℝ) * log 2)) =
      exp (-(c * ((N : ℝ) * log 2))) * exp (c * log 2) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [h]
  push_cast
  ring

/-- The shifted coefficients. -/
def sb (N : ℕ) (b : ℤ → ℂ) (j : ℕ) : ℂ := b ((j : ℤ) - N)

/-- The tower of Weil atoms with the coefficients `dsumW`. -/
noncomputable def watomTower (N : ℕ) (b : ℤ → ℂ) (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑ i ∈ range (2 * N - 1), dsumW (sb N b) (i + 1) * sh (watom φ) (((i + 1 : ℕ) : ℤ) - N) v

lemma sh_watom (φ : ℝ → ℂ) (j : ℤ) (v : ℝ) :
    sh (watom φ) j v = sh φ (j - 1) v - (w0 : ℂ) * sh φ j v + sh φ (j + 1) v := by
  simp only [sh, watom]
  push_cast
  ring_nf

/-- **A dyadic tower whose symbol vanishes at `c = ±1/2` is a tower of Weil atoms.** -/
theorem tower_eq_watomTower {N : ℕ} (hN : 1 ≤ N) (b : ℤ → ℂ)
    (hp : ∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp ((1 / 2) * ((k : ℝ) * log 2)) : ℝ) : ℂ) = 0)
    (hm : ∑ k ∈ Icc (-(N : ℤ)) N, b k * ((exp (-(1 / 2) * ((k : ℝ) * log 2)) : ℝ) : ℂ) = 0)
    (φ : ℝ → ℂ) : watomTower N b φ = tower N b φ := by
  have cr : ∑ j ∈ range (2 * N + 1), ((r ^ j : ℝ) : ℂ) * sb N b j = 0 := by
    have h := sum_shift N b (1 / 2)
    rw [hp, r_eq] at h
    have hne : ((exp (-((1 / 2) * ((N : ℝ) * log 2))) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (exp_pos _).ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  have cq : ∑ j ∈ range (2 * N + 1), ((q ^ j : ℝ) : ℂ) * sb N b j = 0 := by
    have h := sum_shift N b (-(1 / 2))
    rw [hm, q_eq] at h
    have hne : ((exp (-(-(1 / 2) * ((N : ℝ) * log 2))) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (exp_pos _).ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hne
  set M := 2 * N - 1 with hM
  have hM2 : M + 2 = 2 * N + 1 := by omega
  have hα0 : dsumW (sb N b) 0 = 0 := by simp [dsumW]
  have hα1 : dsumW (sb N b) (M + 1) = 0 := by
    rw [show M + 1 = 2 * N by omega]
    exact dsumW_eq_zero _ (by omega) (by omega) cr cq
  have hα2 : dsumW (sb N b) (M + 2) = 0 := by
    rw [hM2]
    exact dsumW_eq_zero _ (by omega) (by omega) cr cq
  funext v
  unfold watomTower tower
  have hatom : ∀ i : ℕ, sh (watom φ) (((i + 1 : ℕ) : ℤ) - N) v =
      sh φ ((i : ℤ) - N) v - (w0 : ℂ) * sh φ (((i + 1 : ℕ) : ℤ) - N) v +
        sh φ (((i + 2 : ℕ) : ℤ) - N) v := by
    intro i
    rw [sh_watom]
    have e1 : (((i + 1 : ℕ) : ℤ) - N) - 1 = (i : ℤ) - N := by push_cast; ring
    have e2 : (((i + 1 : ℕ) : ℤ) - N) + 1 = ((i + 2 : ℕ) : ℤ) - N := by push_cast; ring
    rw [e1, e2]
  simp_rw [hatom]
  have hs := shift_sum_w (dsumW (sb N b)) (fun p => sh φ ((p : ℤ) - N) v) (w0 : ℂ) M hα0 hα1 hα2
  rw [hs, hM2, sum_Icc_eq_range]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    simp [dsumW, V_one, sb]
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have := dsumW_second (sb N b) p'
    simp only [show p' + 1 - 1 = p' by omega, show p' + 1 + 1 = p' + 2 by ring]
    simp only [sb] at this ⊢
    linear_combination this

end AEGIS.DyadicWeilAtomV1

#print axioms AEGIS.DyadicWeilAtomV1.mom_watom
#print axioms AEGIS.DyadicWeilAtomV1.watom_test
#print axioms AEGIS.DyadicWeilAtomV1.watom_logLift_test
#print axioms AEGIS.DyadicWeilAtomV1.mom_tower
#print axioms AEGIS.DyadicWeilAtomV1.tower_test
#print axioms AEGIS.DyadicWeilAtomV1.dsumW_second
#print axioms AEGIS.DyadicWeilAtomV1.tower_eq_watomTower
