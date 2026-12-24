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
import CvSAtomInversionV1

/-!
# The three-point dyadic atom and the dyadic tower

Log coordinates, `d = log 2`. The three-point atom of a profile `φ` is the stencil
`(-1/4, 1/2, -1/4)` of `CvSAtomInversionV1` applied to dyadic translates:
`atom φ v = φ v / 2 - φ (v - log 2) / 4 - φ (v + log 2) / 4`. The dyadic tower is
`tower N b φ v = Σ_{k ∈ [-N, N]} b k · φ (v - k log 2)`, the log-coordinate profile of the
translate families of `RHDyadicTowerV13` (that identification is not proved here).

* `tower_eq_atomTower`: if `Σ b = 0` and `Σ k b k = 0`, the tower is the tower of atoms with the
  coefficients `alpha N b` of `CvSAtomInversionV1` (reused: `shift_sum`, `dsum_*`, `alpha`).
* `mom_tr`: `mom c (φ (· - d)) = e^{c d} · mom c φ` (no hypothesis).
* `mom_atom`: `mom c (atom φ) = -sinh²(c log 2 / 2) · mom c φ`; at `c = 0` the atom has integral `0`.
* `first_moment_atom`: `∫ v · atom φ v = 0`.
* `atom_test`: for a moment-zero repository test `g` of window `L`, `atom (logLift g.1)` is the
  log-lift of a moment-zero repository test of window `L + log 2`.
-/

open MeasureTheory Set Real Finset
open scoped ContDiff

namespace AEGIS.DyadicAtomTowerV1

open AEGIS.MomentKillV1 AEGIS.ClassLinkV1 AEGIS.ExplicitBoundV1 AEGIS.CvSAtomInversionV1
open AEGIS.WeilLogCoordinateIsometryV21 AEGIS.WeilWindowExhaustionV1

/-- Dyadic translate by `k` steps. -/
noncomputable def sh (φ : ℝ → ℂ) (k : ℤ) (v : ℝ) : ℂ := φ (v - (k : ℝ) * log 2)

/-- The three-point dyadic atom. -/
noncomputable def atom (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  (1 / 2) * φ v - (1 / 4) * φ (v - log 2) - (1 / 4) * φ (v + log 2)

/-- The dyadic tower on `[-N, N]`. -/
noncomputable def tower (N : ℕ) (b : ℤ → ℂ) (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑ k ∈ Icc (-(N : ℤ)) N, b k * sh φ k v

/-- The tower of atoms with the coefficients of `CvSAtomInversionV1`. -/
noncomputable def atomTower (N : ℕ) (b : ℤ → ℂ) (φ : ℝ → ℂ) (v : ℝ) : ℂ :=
  ∑ i ∈ range (2 * N - 1), alpha N b (i + 1) * sh (atom φ) (((i + 1 : ℕ) : ℤ) - N) v

lemma sh_atom (φ : ℝ → ℂ) (j : ℤ) (v : ℝ) :
    sh (atom φ) j v = -(1 / 4) * sh φ (j - 1) v + (1 / 2) * sh φ j v - (1 / 4) * sh φ (j + 1) v := by
  simp only [sh, atom]
  push_cast
  ring_nf

/-- `atom_sum` of `CvSAtomInversionV1` for an arbitrary family `E`. -/
theorem sum_atoms_eq {N : ℕ} (hN : 1 ≤ N) (b : ℤ → ℂ)
    (hb0 : ∑ k ∈ Icc (-(N : ℤ)) N, b k = 0) (hb1 : ∑ k ∈ Icc (-(N : ℤ)) N, (k : ℂ) * b k = 0)
    (E : ℤ → ℂ) :
    ∑ i ∈ range (2 * N - 1), alpha N b (i + 1) *
        (-(1 / 4) * E ((i : ℤ) - N) + (1 / 2) * E (((i + 1 : ℕ) : ℤ) - N) -
          (1 / 4) * E (((i + 2 : ℕ) : ℤ) - N)) =
      ∑ k ∈ Icc (-(N : ℤ)) N, b k * E k := by
  set b' : ℕ → ℂ := fun j => b ((j : ℤ) - N) with hb'
  set M := 2 * N - 1 with hM
  have hM2 : M + 2 = 2 * N + 1 := by omega
  have c0 : ∑ j ∈ range (2 * N + 1), b' j = 0 := by rw [← sum_Icc_eq_range]; exact hb0
  have c1 : ∑ j ∈ range (2 * N + 1), (j : ℂ) * b' j = 0 := by
    have e : ∑ j ∈ range (2 * N + 1), (j : ℂ) * b' j =
        ∑ k ∈ Icc (-(N : ℤ)) N, ((k : ℂ) + N) * b k := by
      rw [sum_Icc_eq_range]
      refine sum_congr rfl fun j _ => ?_
      simp only [hb']
      push_cast
      ring
    rw [e]
    simp only [add_mul, sum_add_distrib, hb1, zero_add]
    rw [← mul_sum, hb0, mul_zero]
  have hα0 : alpha N b 0 = 0 := by simp [alpha, dsum_zero]
  have hα1 : alpha N b (M + 1) = 0 := by
    have hQ : M + 1 = 2 * N := by omega
    rw [hQ]
    simp only [alpha]
    rw [dsum_end]
    rw [show (fun j : ℕ => b ((j : ℤ) - N)) = b' from rfl, c0, c1]
    ring
  have hα2 : alpha N b (M + 2) = 0 := by
    rw [hM2]
    simp only [alpha]
    rw [dsum_succ, dsum_end, show (fun j : ℕ => b ((j : ℤ) - N)) = b' from rfl, c0, c1]
    ring
  have hs := shift_sum (alpha N b) (fun p => E ((p : ℤ) - N)) M hα0 hα1 hα2
  rw [hs, hM2, sum_Icc_eq_range]
  refine sum_congr rfl fun p _ => ?_
  congr 1
  simp only [alpha]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h
    simp [dsum]
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have := dsum_second (fun j : ℕ => b ((j : ℤ) - N)) p'
    simp only [show p' + 1 - 1 = p' by omega, show p' + 1 + 1 = p' + 2 by ring]
    linear_combination this

/-- A dyadic tower whose coefficients have zero sum and zero first moment is a tower of atoms. -/
theorem tower_eq_atomTower {N : ℕ} (hN : 1 ≤ N) (b : ℤ → ℂ)
    (hb0 : ∑ k ∈ Icc (-(N : ℤ)) N, b k = 0) (hb1 : ∑ k ∈ Icc (-(N : ℤ)) N, (k : ℂ) * b k = 0)
    (φ : ℝ → ℂ) : atomTower N b φ = tower N b φ := by
  funext v
  unfold atomTower tower
  have e : ∀ i : ℕ, sh (atom φ) (((i + 1 : ℕ) : ℤ) - N) v =
      -(1 / 4) * sh φ ((i : ℤ) - N) v + (1 / 2) * sh φ (((i + 1 : ℕ) : ℤ) - N) v -
        (1 / 4) * sh φ (((i + 2 : ℕ) : ℤ) - N) v := by
    intro i
    rw [sh_atom]
    have e1 : (((i + 1 : ℕ) : ℤ) - N) - 1 = (i : ℤ) - N := by push_cast; ring
    have e2 : (((i + 1 : ℕ) : ℤ) - N) + 1 = ((i + 2 : ℕ) : ℤ) - N := by push_cast; ring
    rw [e1, e2]
  simp only [e]
  exact sum_atoms_eq hN b hb0 hb1 (fun k => sh φ k v)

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

lemma coef_eq (c : ℝ) :
    (1 / 2 : ℝ) - 1 / 4 * exp (c * log 2) - 1 / 4 * exp (c * -log 2) =
      -(sinh (c * log 2 / 2) ^ 2) := by
  have h1 : exp (c * log 2) = exp (c * log 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : exp (c * -log 2) = exp (-(c * log 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h3 : exp (c * log 2 / 2) * exp (-(c * log 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h1, h2, Real.sinh_eq]
  linear_combination (-1 / 2) * h3

lemma integrable_tr_mul {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (c d : ℝ) :
    Integrable (fun v => φ (v - d) * ((exp (c * v) : ℝ) : ℂ)) := by
  have h1 : Continuous (fun v => φ (v - d)) := hc.comp (continuous_sub_right d)
  have h2 : HasCompactSupport (fun v => φ (v - d)) := by
    have := hs.comp_homeomorph (Homeomorph.subRight d)
    simpa [Function.comp_def] using this
  have h3 : Continuous (fun v : ℝ => ((exp (c * v) : ℝ) : ℂ)) := by fun_prop
  exact (h1.mul h3).integrable_of_hasCompactSupport h2.mul_right

/-- The atom multiplies every exponential moment by `-sinh²(c log 2 / 2)`. -/
theorem mom_atom {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (c : ℝ) :
    mom c (atom φ) = ((-(sinh (c * log 2 / 2) ^ 2) : ℝ) : ℂ) * mom c φ := by
  have i0 : Integrable (fun v => φ v * ((exp (c * v) : ℝ) : ℂ)) := by
    simpa using integrable_tr_mul hc hs c 0
  have i1 := integrable_tr_mul hc hs c (log 2)
  have i2 := integrable_tr_mul hc hs c (-log 2)
  have h1 : ∫ v, φ (v - log 2) * ((exp (c * v) : ℝ) : ℂ) =
      ((exp (c * log 2) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) := mom_tr φ c (log 2)
  have h2 : ∫ v, φ (v - -log 2) * ((exp (c * v) : ℝ) : ℂ) =
      ((exp (c * -log 2) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) := mom_tr φ c (-log 2)
  have e : (fun v => atom φ v * ((exp (c * v) : ℝ) : ℂ)) = fun v =>
      (1 / 2) * (φ v * ((exp (c * v) : ℝ) : ℂ)) -
        (1 / 4) * (φ (v - log 2) * ((exp (c * v) : ℝ) : ℂ)) -
        (1 / 4) * (φ (v - -log 2) * ((exp (c * v) : ℝ) : ℂ)) := by
    funext v; simp only [atom, sub_neg_eq_add]; ring
  show ∫ v, atom φ v * ((exp (c * v) : ℝ) : ℂ) =
    ((-(sinh (c * log 2 / 2) ^ 2) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ)
  rw [e, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, h1, h2, ← coef_eq c]
  · push_cast
    ring
  all_goals first
    | exact i0.const_mul _
    | exact i1.const_mul _
    | exact i2.const_mul _
    | exact (i0.const_mul _).sub (i1.const_mul _)

/-- The atom has integral `0`. -/
theorem integral_atom {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∫ v, atom φ v = 0 := by
  have h := mom_atom hc hs 0
  simp only [zero_mul, zero_div, sinh_zero, mom, exp_zero, Complex.ofReal_one, mul_one] at h
  rw [h]; simp

/-- The atom has first moment `0`. -/
theorem first_moment_atom {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∫ v : ℝ, ((v : ℝ) : ℂ) * atom φ v = 0 := by
  have ip : ∀ d : ℝ, Integrable (fun v : ℝ => ((v : ℝ) : ℂ) * φ (v - d)) := by
    intro d
    have h1 : Continuous (fun v => φ (v - d)) := hc.comp (continuous_sub_right d)
    have h2 : HasCompactSupport (fun v => φ (v - d)) := by
      have := hs.comp_homeomorph (Homeomorph.subRight d)
      simpa [Function.comp_def] using this
    exact ((Complex.continuous_ofReal.mul h1)).integrable_of_hasCompactSupport h2.mul_left
  have i0 : Integrable φ := hc.integrable_of_hasCompactSupport hs
  have i3 : Integrable (fun w : ℝ => ((w : ℝ) : ℂ) * φ w) := by simpa using ip 0
  have hv : ∀ d : ℝ, (∫ v : ℝ, ((v : ℝ) : ℂ) * φ (v - d)) =
      (∫ v : ℝ, ((v : ℝ) : ℂ) * φ v) + (d : ℂ) * ∫ v, φ v := by
    intro d
    have hshift := integral_sub_right_eq_self (μ := volume)
      (fun w : ℝ => ((w + d : ℝ) : ℂ) * φ w) d
    simp only [sub_add_cancel] at hshift
    have e : (fun w : ℝ => ((w + d : ℝ) : ℂ) * φ w) =
        fun w : ℝ => ((w : ℝ) : ℂ) * φ w + (d : ℂ) * φ w := by
      funext w; push_cast; ring
    rw [hshift, e, integral_add i3 (i0.const_mul _), integral_const_mul]
  have e : (fun v : ℝ => ((v : ℝ) : ℂ) * atom φ v) = fun v : ℝ =>
      (1 / 2) * (((v : ℝ) : ℂ) * φ (v - 0)) - (1 / 4) * (((v : ℝ) : ℂ) * φ (v - log 2)) -
        (1 / 4) * (((v : ℝ) : ℂ) * φ (v - -log 2)) := by
    funext v; simp only [atom, sub_zero, sub_neg_eq_add]; ring
  rw [e, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
    integral_const_mul, hv 0, hv (log 2), hv (-log 2)]
  · push_cast
    ring
  all_goals first
    | exact (ip 0).const_mul _
    | exact (ip _).const_mul _
    | exact ((ip 0).const_mul _).sub ((ip _).const_mul _)

lemma atom_contDiff {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (atom φ) := by
  unfold atom
  exact ((contDiff_const.mul hφ).sub (contDiff_const.mul (hφ.comp (contDiff_id.sub contDiff_const)))).sub
    (contDiff_const.mul (hφ.comp (contDiff_id.add contDiff_const)))

lemma atom_tsupport {φ : ℝ → ℂ} {L : ℝ} (h : tsupport φ ⊆ Icc (-L) L) :
    tsupport (atom φ) ⊆ Icc (-(L + log 2)) (L + log 2) := by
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
  simp [atom, a1, a2, a3]

/-- The atom of a moment-zero repository test of window `L` is the log-lift of a moment-zero
repository test of window `L + log 2`. -/
theorem atom_test (g : WeilCompactSmoothGV1) (hmom : WeilMomentConditionsV1 g) {L : ℝ}
    (hw : LogWindowContainsV1 g L) :
    ∃ g' : WeilCompactSmoothGV1, logLift g'.1 = atom (logLift g.1) ∧
      WeilMomentConditionsV1 g' ∧ LogWindowContainsV1 g' (L + log 2) := by
  set φ := atom (logLift g.1)
  have hφ : ContDiff ℝ ∞ φ := atom_contDiff (logLift_contDiff g)
  have hs : tsupport φ ⊆ Icc (-(L + log 2)) (L + log 2) := atom_tsupport hw
  have hR : ∀ u, |L + log 2| + 1 ≤ |u| → φ u = 0 := by
    intro u hu
    by_contra h0
    have h1 := hs (subset_tsupport φ h0)
    simp only [Set.mem_Icc] at h1
    have h2 : |u| ≤ |L + log 2| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (L + log 2), neg_abs_le (L + log 2), h1.1, h1.2]
    linarith
  have hb := (AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom g).mp hmom
  have hc := logLift_continuous g
  have hcs := logLift_hasCompactSupport g
  refine ⟨ofLog φ hφ hR, logLift_ofLog φ hφ hR, (ofLog_moments φ hφ hR).mpr ⟨?_, ?_⟩,
    (ofLog_window φ hφ hR _).mpr hs⟩
  · rw [mom_atom hc hcs, hb.1, mul_zero]
  · rw [mom_atom hc hcs, hb.2, mul_zero]

end AEGIS.DyadicAtomTowerV1

#print axioms AEGIS.DyadicAtomTowerV1.tower_eq_atomTower
#print axioms AEGIS.DyadicAtomTowerV1.mom_tr
#print axioms AEGIS.DyadicAtomTowerV1.mom_atom
#print axioms AEGIS.DyadicAtomTowerV1.integral_atom
#print axioms AEGIS.DyadicAtomTowerV1.first_moment_atom
#print axioms AEGIS.DyadicAtomTowerV1.atom_test
