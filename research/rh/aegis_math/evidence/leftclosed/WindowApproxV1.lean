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

import LeftClosedReductionV1
import DilationConvergenceV1
import WeilMomentKillerPacketRangeV1

/-!
Every admissible test of a Weil window `Ls` is a limit of admissible tests of
strictly smaller windows (`WindowApproxAt`), hence every window is left-closed.
The approximating tests are the moment-killer dilations of the test itself.
-/

open Set Filter Topology Complex MeasureTheory Function
open scoped ContDiff
open AEGIS.WeilMomentKillerConstructionV1 AEGIS.WeilLogChangeOfVariablesV1
open AEGIS.DilationBoundsV1 AEGIS.DilationConvergenceV1 AEGIS.WeilWindowExhaustionV1
open AEGIS.WeilLogCoordinateIsometryV21 (logLift)

namespace AEGIS.WindowApproxV1

lemma logLift_continuous (g : _root_.WeilCompactSmoothGV1) : Continuous (logLift g.1) := by
  unfold logLift
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
    (g.2.1.continuous.comp Real.continuous_exp)

lemma support_logLift_subset {g : _root_.WeilCompactSmoothGV1} {L : ℝ} (hw : LogWindowContainsV1 g L) :
    support (logLift g.1) ⊆ Ioo (-L) L := by
  rw [← interior_Icc]
  exact (logLift_continuous g).isOpen_support.subset_interior_iff.mpr
    ((subset_tsupport _).trans hw)

lemma window_vanish {g : _root_.WeilCompactSmoothGV1} {L : ℝ} (hw : LogWindowContainsV1 g L) {x : ℝ}
    (hx : x ≤ Real.exp (-L) ∨ Real.exp L ≤ x) : g.1 x = 0 := by
  by_contra hne
  rcases le_or_gt x 0 with h0 | h0
  · exact (not_lt.mpr h0) (g.2.2.2 (subset_tsupport _ hne))
  · have hs : Real.log x ∈ support (logLift g.1) := by
      simp only [mem_support, logLift]
      refine mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') ?_
      rwa [Real.exp_log h0]
    have hm := support_logLift_subset hw hs
    rcases hx with hx | hx
    · have : Real.log x ≤ -L := by rw [← Real.log_exp (-L)]; exact Real.log_le_log h0 hx
      linarith [hm.1]
    · have : L ≤ Real.log x := by
        rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos L) hx
      linarith [hm.2]

/-- A test from a smooth function with support in `[α, β] ⊂ (0, ∞)`. -/
def mkTest (h : ℝ → ℂ) (hs : ContDiff ℝ ∞ h) {α β : ℝ} (hα : 0 < α)
    (hz : ∀ x, x < α ∨ β < x → h x = 0) : _root_.WeilCompactSmoothGV1 :=
  ⟨h, hs, by
    refine HasCompactSupport.intro (isCompact_Icc (a := α) (b := β)) fun x hx => hz x ?_
    simp only [mem_Icc, not_and_or, not_le] at hx; exact hx, by
    refine (closure_minimal (fun x hx => ?_) isClosed_Icc : tsupport h ⊆ Icc α β).trans
      fun x hx => lt_of_lt_of_le hα hx.1
    by_contra hn
    simp only [mem_Icc, not_and_or, not_le] at hn
    exact hx (hz x hn)⟩

section Dil
variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ}
  (hl : ∀ t, t ≤ a → ψ t = 0) (hr : ∀ t, b ≤ t → ψ t = 0) {s : ℝ} (hs0 : 0 < s)
include hψ hl hr hs0

omit hr in
lemma dil_zero_le : ∀ u, u ≤ s * a → dil ψ s u = 0 := by
  intro u hu
  have h1 : u / s ≤ a := by rw [div_le_iff₀ hs0]; linarith
  have d1 := deriv_zero_left hψ hl
  have d2 := deriv_zero_left (contDiff_deriv hψ) d1
  simp [dil, d1 _ h1, d2 _ h1]

omit hl in
lemma dil_zero_ge : ∀ u, s * b ≤ u → dil ψ s u = 0 := by
  intro u hu
  have h1 : b ≤ u / s := by rw [le_div_iff₀ hs0]; linarith
  have d1 := deriv_zero_right hψ hr
  have d2 := deriv_zero_right (contDiff_deriv hψ) d1
  simp [dil, d1 _ h1, d2 _ h1]

omit hl hr hs0 in
lemma dil_contDiff : ContDiff ℝ ∞ (dil ψ s) := by
  rw [← momentKiller_dil hψ s]
  exact momentKiller_contDiff (hψ.comp (contDiff_id.div_const s))

lemma hasCompactSupport_dilψ : HasCompactSupport fun u => ψ (u / s) :=
  hasCompactSupport_of_tails (b := s * a) (B := s * b)
    (fun u hu => hl _ (by rw [div_le_iff₀ hs0]; linarith))
    (fun u hu => hr _ (by rw [le_div_iff₀ hs0]; linarith))

lemma dil_moments : (∫ u, dil ψ s u) = 0 ∧ (∫ u, dil ψ s u * Real.exp u) = 0 := by
  rw [← momentKiller_dil hψ s]
  exact ⟨integral_momentKiller (hψ.comp (contDiff_id.div_const s))
      (hasCompactSupport_dilψ hψ hl hr hs0),
    integral_momentKiller_mul_exp (hψ.comp (contDiff_id.div_const s))
      (hasCompactSupport_dilψ hψ hl hr hs0)⟩

end Dil

section Packets
variable {φ : ℝ → ℝ} {b B : ℝ}

lemma packet_integrable (hφ : ContDiff ℝ ∞ φ) (hb : ∀ u ≤ b, φ u = 0)
    (hB : ∀ u, B ≤ u → φ u = 0) : Integrable (mulPacket φ) :=
  (mulPacket_contDiff hφ hb).continuous.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mulPacket_subset hb hB))

lemma inv_mul_packet (x : ℝ) :
    x⁻¹ * mulPacket φ x = mulPacket (fun u => Real.exp (-u) * φ u) x := by
  unfold mulPacket; split_ifs with h
  · show x⁻¹ * φ (Real.log x) = Real.exp (-Real.log x) * φ (Real.log x)
    rw [Real.exp_neg, Real.exp_log h]
  · simp

lemma inv_packet_integrable (hφ : ContDiff ℝ ∞ φ) (hb : ∀ u ≤ b, φ u = 0)
    (hB : ∀ u, B ≤ u → φ u = 0) : Integrable (fun x => x⁻¹ * mulPacket φ x) := by
  simp only [inv_mul_packet]
  exact packet_integrable (b := b) (B := B) ((Real.contDiff_exp.comp contDiff_neg).mul hφ)
    (fun u (hu : u ≤ b) => by simp [hb u hu]) (fun u (hu : B ≤ u) => by simp [hB u hu])

end Packets

section Test
variable {ψr ψi : ℝ → ℝ} (hψr : ContDiff ℝ ∞ ψr) (hψi : ContDiff ℝ ∞ ψi) {a b : ℝ}
  (hlr : ∀ t, t ≤ a → ψr t = 0) (hrr : ∀ t, b ≤ t → ψr t = 0)
  (hli : ∀ t, t ≤ a → ψi t = 0) (hri : ∀ t, b ≤ t → ψi t = 0) {s : ℝ} (hs0 : 0 < s)
include hψr hψi hlr hrr hli hri hs0

lemma gs_contDiff : ContDiff ℝ ∞ (gs ψr ψi s) := by
  unfold gs
  exact (Complex.ofRealCLM.contDiff.comp
      (mulPacket_contDiff (dil_contDiff hψr) (dil_zero_le hψr hlr hs0))).add
    ((Complex.ofRealCLM.contDiff.comp
      (mulPacket_contDiff (dil_contDiff hψi) (dil_zero_le hψi hli hs0))).mul contDiff_const)

lemma gs_zero : ∀ x, x < Real.exp (s * a) ∨ Real.exp (s * b) < x → gs ψr ψi s x = 0 := by
  intro x hx
  simp only [gs]
  rw [packet_zero (dil_zero_le hψr hlr hs0) (dil_zero_ge hψr hrr hs0) hx,
    packet_zero (dil_zero_le hψi hli hs0) (dil_zero_ge hψi hri hs0) hx]
  simp

lemma gs_moments : (∫ x in Ioi (0 : ℝ), gs ψr ψi s x / (x : ℂ)) = 0 ∧
    (∫ x in Ioi (0 : ℝ), gs ψr ψi s x) = 0 := by
  have vlr := dil_zero_le hψr hlr hs0; have vrr := dil_zero_ge hψr hrr hs0
  have vli := dil_zero_le hψi hli hs0; have vri := dil_zero_ge hψi hri hs0
  have cr := dil_contDiff (s := s) hψr; have ci := dil_contDiff (s := s) hψi
  have mr := dil_moments hψr hlr hrr hs0; have mi := dil_moments hψi hli hri hs0
  constructor
  · have e : (fun x : ℝ => gs ψr ψi s x / (x : ℂ)) = fun x =>
        ((x⁻¹ * mulPacket (dil ψr s) x : ℝ) : ℂ) + ((x⁻¹ * mulPacket (dil ψi s) x : ℝ) : ℂ) * I := by
      funext x; simp only [gs]; push_cast; rw [div_eq_mul_inv]; ring
    have hA : Integrable (fun x : ℝ => ((x⁻¹ * mulPacket (dil ψr s) x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := (inv_packet_integrable cr vlr vrr).integrableOn.ofReal
    have hB : Integrable (fun x : ℝ => ((x⁻¹ * mulPacket (dil ψi s) x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := (inv_packet_integrable ci vli vri).integrableOn.ofReal
    rw [e, integral_add hA (hB.mul_const I),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_mulPacket_inv cr.continuous vlr vrr, integral_mulPacket_inv ci.continuous vli vri,
      mr.1, mi.1]
    simp
  · simp only [gs]
    have hA : Integrable (fun x : ℝ => ((mulPacket (dil ψr s) x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := (packet_integrable cr vlr vrr).integrableOn.ofReal
    have hB : Integrable (fun x : ℝ => ((mulPacket (dil ψi s) x : ℝ) : ℂ))
        (volume.restrict (Ioi 0)) := (packet_integrable ci vli vri).integrableOn.ofReal
    rw [integral_add hA (hB.mul_const I),
      integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_mulPacket cr.continuous vlr vrr, integral_mulPacket ci.continuous vli vri,
      mr.2, mi.2]
    simp

/-- The dilated test. -/
noncomputable def gsTest : _root_.WeilCompactSmoothGV1 :=
  mkTest (gs ψr ψi s) (gs_contDiff hψr hψi hlr hrr hli hri hs0) (Real.exp_pos (s * a))
    (gs_zero hψr hψi hlr hrr hli hri hs0)

lemma gsTest_moments : _root_.WeilMomentConditionsV1 (gsTest hψr hψi hlr hrr hli hri hs0) :=
  gs_moments hψr hψi hlr hrr hli hri hs0

lemma gsTest_window {L : ℝ} (ha : a = -L) (hb : b = L) :
    LogWindowContainsV1 (gsTest hψr hψi hlr hrr hli hri hs0) (s * L) := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  have hne : gs ψr ψi s (Real.exp t) ≠ 0 := by
    intro h; apply ht
    show logLift (gs ψr ψi s) t = 0
    simp [logLift, h]
  have := mt (gs_zero hψr hψi hlr hrr hli hri hs0 (Real.exp t)) hne
  simp only [not_or, not_lt, Real.exp_le_exp] at this
  subst ha hb
  constructor <;> linarith [this.1, this.2]

end Test

/-- Every admissible test of the window `Ls` is approximated by admissible tests of
strictly smaller windows, with convergence of the arithmetic side. -/
theorem windowApprox (Ls : ℝ) : AEGIS.LeftClosedReductionV1.WindowApproxAt Ls := by
  intro g hm hw
  rcases le_or_gt Ls 0 with hL | hL
  · -- the window is empty
    have hsup : support (logLift g.1) = ∅ := by
      refine eq_empty_of_subset_empty ((support_logLift_subset hw).trans ?_)
      intro t ht; simp only [mem_Ioo] at ht; linarith [ht.1, ht.2]
    refine ⟨fun _ => g, fun _ => Ls - 1, fun _ => by linarith, fun _ => hm, fun _ => ?_,
      tendsto_const_nhds⟩
    show tsupport (logLift g.1) ⊆ _
    rw [tsupport, hsup, closure_empty]; exact empty_subset _
  · obtain ⟨ψr, ψi, hψr, hψi, hlr, hrr, hli, hri, heq⟩ :=
      AEGIS.WeilMomentKillerPacketRangeV1.exists_momentKiller_packet g hm (a := -Ls) (b := Ls)
        (by linarith) (fun x hx => window_vanish hw (Or.inl hx))
        (fun x hx => window_vanish hw (Or.inr hx))
    set s : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
    have hs1 : ∀ n, 1 / 2 ≤ s n := fun n => by
      have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      simp only [s]; linarith
    have hslt : ∀ n, s n < 1 := fun n => by
      have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      simp only [s]; linarith
    have hs0 : ∀ n, 0 < s n := fun n => by linarith [hs1 n]
    have hs : Tendsto s atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rw [sub_zero] at this; exact this
    refine ⟨fun n => gsTest hψr hψi hlr hrr hli hri (hs0 n), fun n => s n * Ls,
      fun n => by nlinarith [hslt n], fun n => gsTest_moments hψr hψi hlr hrr hli hri (hs0 n),
      fun n => gsTest_window hψr hψi hlr hrr hli hri (hs0 n) rfl rfl, ?_⟩
    have hg : g.1 = g1 ψr ψi := funext heq
    have hlim := tendsto_explicit_dilated (by linarith) hL.le hψr hψi hlr hrr hli hri hs1
      (fun n => (hslt n).le) hs
    have hre := (Complex.continuous_re.tendsto _).comp hlim
    change Tendsto (fun n => (WeilExplicitRightSideV1
      (AEGIS.AutocorrelationBoundsV1.AC (gs ψr ψi (s n)))).re) atTop
      (𝓝 (WeilExplicitRightSideV1 (AEGIS.AutocorrelationBoundsV1.AC g.1)).re)
    rw [hg]; exact hre

/-- Every Weil window is left-closed. -/
theorem leftClosedAt_all (Ls : ℝ) : AEGIS.WindowFirstFallV1.LeftClosedAt Ls :=
  AEGIS.LeftClosedReductionV1.leftClosedAt_of_approx (windowApprox Ls)

/-- From the window `13/16`: either all windows hold, or there is a largest good window
`Ls ≥ 13/16`, and every window above it fails. -/
theorem first_fall_attained {L0 : ℝ} (h0 : WindowArithmeticNonpositiveV1 L0) :
    (∀ L, WindowArithmeticNonpositiveV1 L) ∨ ∃ Ls, L0 ≤ Ls ∧
      (∀ L, L ≤ Ls → WindowArithmeticNonpositiveV1 L) ∧
      (∀ L, Ls < L → ¬ WindowArithmeticNonpositiveV1 L) :=
  AEGIS.LeftClosedReductionV1.first_fall_closed_of_approx h0 windowApprox

end AEGIS.WindowApproxV1

#print axioms AEGIS.WindowApproxV1.windowApprox
#print axioms AEGIS.WindowApproxV1.leftClosedAt_all
#print axioms AEGIS.WindowApproxV1.first_fall_attained
