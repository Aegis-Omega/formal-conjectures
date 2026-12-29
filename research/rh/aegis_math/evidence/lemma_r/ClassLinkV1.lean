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

import ExplicitBoundV1
import MomentBridgeRepoV1

/-!
# Lemma R, step R5d: the class link in log coordinates

`ofLog φ` is the repository test `x ↦ x^{-1/2} φ(log x)` (`0` for `x ≤ 0`) for a smooth
`φ : ℝ → ℂ` that vanishes for `|u| ≥ R`; `logLift_ofLog`: its log-lift is `φ`.

* `window_iff`: `WindowArithmeticNonpositiveV1 L` holds iff `0 ≤ Q L φ` for every smooth
  `φ` with `tsupport φ ⊆ [-L, L]`, `mom (-1/2) φ = 0` and `mom (1/2) φ = 0`.
* `dil_admissible`: the contraction `v ↦ φ (v / s)` (`s > 0`) is smooth with support in
  `[-sL, sL]`.
* `kill_admissible`: `kill G φp φm` (R4) is smooth with support in `[-L, L]` when `G`, `φp`, `φm`
  are; `exists_biorthogonal` (R4) gives smooth `φp`, `φm` with support in `(-r, r)`.

So the corrected contractions of R4 are profiles of repository tests (`ofLog`) of the same window.
-/

open MeasureTheory Set Real Filter
open scoped ContDiff Topology

namespace AEGIS.ClassLinkV1

open AEGIS.MomentKillV1 AEGIS.ExplicitBoundV1
open AEGIS.WeilLogCoordinateIsometryV21 AEGIS.WeilWindowExhaustionV1

/-- `x ↦ x^{-1/2} φ (log x)` on `x > 0`, `0` on `x ≤ 0`. -/
noncomputable def ofLogFun (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ((exp (-(log x / 2)) : ℝ) : ℂ) * φ (log x) else 0

lemma ofLogFun_zero {φ : ℝ → ℂ} {R : ℝ} (hR : ∀ u, R ≤ |u| → φ u = 0) :
    ∀ x, x < exp (-R) ∨ exp R < x → ofLogFun φ x = 0 := by
  intro x hx
  unfold ofLogFun
  split_ifs with h
  · have : φ (log x) = 0 := by
      apply hR
      rcases hx with hx | hx
      · have : log x < -R := (log_lt_iff_lt_exp h).mpr hx
        exact le_abs.mpr (Or.inr (by linarith))
      · have : R < log x := (lt_log_iff_exp_lt h).mpr hx
        exact le_abs.mpr (Or.inl this.le)
    rw [this, mul_zero]
  · rfl

lemma ofLogFun_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ u, R ≤ |u| → φ u = 0) : ContDiff ℝ ∞ (ofLogFun φ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge 0 x with hx | hx
  · have hEq : ofLogFun φ =ᶠ[𝓝 x] fun y => ((exp (-(log y / 2)) : ℝ) : ℂ) * φ (log y) :=
      eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => if_pos hy)
    have h1 : ContDiffAt ℝ ∞ Real.log x := Real.contDiffAt_log.2 (ne_of_gt hx)
    have h2 : ContDiffAt ℝ ∞ (fun y => φ (log y)) x := hφ.contDiffAt.comp x h1
    have h3 : ContDiffAt ℝ ∞ (fun y => ((exp (-(log y / 2)) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (Real.contDiff_exp.contDiffAt.comp x (h1.div_const 2).neg)
    exact (h3.mul h2).congr_of_eventuallyEq hEq
  · have hmem : Iio (exp (-R)) ∈ 𝓝 x := Iio_mem_nhds (lt_of_le_of_lt hx (exp_pos _))
    have hEq : ofLogFun φ =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      eventuallyEq_of_mem hmem (fun y hy => ofLogFun_zero hR y (Or.inl hy))
    exact contDiffAt_const.congr_of_eventuallyEq hEq

/-- The repository test with log profile `φ`. -/
noncomputable def ofLog (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ u, R ≤ |u| → φ u = 0) : WeilCompactSmoothGV1 :=
  ⟨ofLogFun φ, ofLogFun_contDiff hφ hR, by
    refine HasCompactSupport.intro (isCompact_Icc (a := exp (-R)) (b := exp R))
      fun x hx => ofLogFun_zero hR x ?_
    simp only [mem_Icc, not_and_or, not_le] at hx; exact hx, by
    refine (closure_minimal (fun x hx => ?_) isClosed_Icc :
      tsupport (ofLogFun φ) ⊆ Icc (exp (-R)) (exp R)).trans fun x hx => lt_of_lt_of_le (exp_pos _) hx.1
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    exact hx (ofLogFun_zero hR x hn)⟩

theorem logLift_ofLog (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ u, R ≤ |u| → φ u = 0) : logLift (ofLog φ hφ hR).1 = φ := by
  funext t
  show ((exp (t / 2) : ℝ) : ℂ) * ofLogFun φ (exp t) = φ t
  unfold ofLogFun
  rw [if_pos (exp_pos t), log_exp, ← mul_assoc, ← Complex.ofReal_mul, ← exp_add,
    show t / 2 + -(t / 2) = 0 by ring, exp_zero, Complex.ofReal_one, one_mul]

theorem ofLog_moments (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ u, R ≤ |u| → φ u = 0) :
    WeilMomentConditionsV1 (ofLog φ hφ hR) ↔ mom (-(1 / 2)) φ = 0 ∧ mom (1 / 2) φ = 0 := by
  rw [AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom, logLift_ofLog]

theorem ofLog_window (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) {R : ℝ}
    (hR : ∀ u, R ≤ |u| → φ u = 0) (L : ℝ) :
    LogWindowContainsV1 (ofLog φ hφ hR) L ↔ tsupport φ ⊆ Icc (-L) L := by
  unfold LogWindowContainsV1
  rw [logLift_ofLog]

lemma logLift_contDiff (g : WeilCompactSmoothGV1) : ContDiff ℝ ∞ (logLift g.1) := by
  unfold logLift
  exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const 2))).mul
    (g.2.1.comp Real.contDiff_exp)

/-- R5d. The window statement in log coordinates. -/
theorem window_iff (L : ℝ) :
    WindowArithmeticNonpositiveV1 L ↔
      ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Icc (-L) L →
        mom (-(1 / 2)) φ = 0 → mom (1 / 2) φ = 0 → 0 ≤ Q L φ := by
  constructor
  · intro h φ hφ hs hm hp
    have hR : ∀ u, |L| + 1 ≤ |u| → φ u = 0 := by
      intro u hu
      by_contra h0
      have h1 := hs (subset_tsupport φ h0)
      simp only [mem_Icc] at h1
      have h2 : |u| ≤ |L| := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self L, neg_abs_le L, h1.1, h1.2]
      linarith
    have hw : LogWindowContainsV1 (ofLog φ hφ hR) L := (ofLog_window φ hφ hR L).mpr hs
    have hmom := (ofLog_moments φ hφ hR).mpr ⟨hm, hp⟩
    have h1 := h _ hmom hw
    rw [explicit_window _ hw, logLift_ofLog] at h1
    linarith
  · intro h g hmom hw
    rw [explicit_window g hw]
    have hb := (AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom g).mp hmom
    have := h (logLift g.1) (logLift_contDiff g) hw hb.1 hb.2
    linarith

/-- The contraction `v ↦ φ (v / s)` of a profile of window `L` has window `s L`. -/
theorem dil_admissible {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) {L s : ℝ} (hs : 0 < s)
    (h : tsupport φ ⊆ Icc (-L) L) :
    ContDiff ℝ ∞ (fun v => φ (v / s)) ∧ tsupport (fun v => φ (v / s)) ⊆ Icc (-(s * L)) (s * L) := by
  refine ⟨hφ.comp (contDiff_id.div_const s), closure_minimal (fun v hv => ?_) isClosed_Icc⟩
  have h1 := h (subset_tsupport φ (show φ (v / s) ≠ 0 from hv))
  simp only [mem_Icc] at h1 ⊢
  have a1 := h1.1
  have a2 := h1.2
  rw [le_div_iff₀ hs] at a1
  rw [div_le_iff₀ hs] at a2
  constructor <;> nlinarith

/-- The moment correction of R4 keeps smoothness and the window. -/
theorem kill_admissible {G : ℝ → ℂ} {φp φm : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hp : ContDiff ℝ ∞ φp) (hm : ContDiff ℝ ∞ φm) {L : ℝ} (sG : tsupport G ⊆ Icc (-L) L)
    (sp : tsupport φp ⊆ Icc (-L) L) (sm : tsupport φm ⊆ Icc (-L) L) :
    ContDiff ℝ ∞ (kill G φp φm) ∧ tsupport (kill G φp φm) ⊆ Icc (-L) L := by
  refine ⟨?_, closure_minimal (fun v hv => ?_) isClosed_Icc⟩
  · unfold kill
    exact (hG.sub (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hp))).sub
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hm))
  · by_contra hn
    apply hv
    have h1 : G v = 0 := by
      by_contra h; exact hn (sG (subset_tsupport G h))
    have h2 : φp v = 0 := by
      by_contra h; exact hn (sp (subset_tsupport φp h))
    have h3 : φm v = 0 := by
      by_contra h; exact hn (sm (subset_tsupport φm h))
    simp [kill, h1, h2, h3]

end AEGIS.ClassLinkV1

#print axioms AEGIS.ClassLinkV1.logLift_ofLog
#print axioms AEGIS.ClassLinkV1.window_iff
#print axioms AEGIS.ClassLinkV1.dil_admissible
#print axioms AEGIS.ClassLinkV1.kill_admissible
