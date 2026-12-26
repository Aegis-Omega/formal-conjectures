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

import DilationBoundsV1
import AutocorrelationContinuityV1

/-!
The explicit side of the autocorrelation of the dilated moment-killer tests
`g_s = mulPacket (momentKiller ψr(·/s)) + mulPacket (momentKiller ψi(·/s)) · I`
converges, as `s → 1`, `s ∈ [1/2, 1]`, to the explicit side for `s = 1`.
-/

open Set Filter Topology Complex
open scoped ContDiff
open AEGIS.WeilMomentKillerConstructionV1 AEGIS.WeilLogChangeOfVariablesV1
open AEGIS.DilationBoundsV1 AEGIS.AutocorrelationBoundsV1

namespace AEGIS.DilationConvergenceV1

/-- The complex test built from two real potentials at scale `s`. -/
noncomputable def gs (ψr ψi : ℝ → ℝ) (s x : ℝ) : ℂ :=
  (mulPacket (dil ψr s) x : ℂ) + (mulPacket (dil ψi s) x : ℂ) * I

/-- The same test at `s = 1`, written with `momentKiller`. -/
noncomputable def g1 (ψr ψi : ℝ → ℝ) (x : ℝ) : ℂ :=
  (mulPacket (momentKiller ψr) x : ℂ) + (mulPacket (momentKiller ψi) x : ℂ) * I

lemma norm_comb (p q : ℝ) : ‖(p : ℂ) + (q : ℂ) * I‖ ≤ |p| + |q| := by
  refine (norm_add_le _ _).trans ?_
  simp [Complex.norm_real, Real.norm_eq_abs]

lemma continuous_of_lip {h : ℝ → ℂ} {K : ℝ} (hK : ∀ x y, ‖h x - h y‖ ≤ K * |x - y|) :
    Continuous h := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => hK y x) ?_
  have := ((continuous_id.sub (continuous_const (y := x))).abs.tendsto x)
  simpa using this.const_mul K

lemma mulPacket_tendsto {φ : ℕ → ℝ → ℝ} {Φ : ℝ → ℝ}
    (h : ∀ u, Tendsto (fun n => φ n u) atTop (𝓝 (Φ u))) (x : ℝ) :
    Tendsto (fun n => mulPacket (φ n) x) atTop (𝓝 (mulPacket Φ x)) := by
  unfold mulPacket; split_ifs
  · exact h _
  · exact tendsto_const_nhds

theorem tendsto_explicit_dilated {ψr ψi : ℝ → ℝ} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hψr : ContDiff ℝ ∞ ψr) (hψi : ContDiff ℝ ∞ ψi)
    (hlr : ∀ t, t ≤ a → ψr t = 0) (hrr : ∀ t, b ≤ t → ψr t = 0)
    (hli : ∀ t, t ≤ a → ψi t = 0) (hri : ∀ t, b ≤ t → ψi t = 0)
    {s : ℕ → ℝ} (hs1 : ∀ n, 1 / 2 ≤ s n) (hs2 : ∀ n, s n ≤ 1) (hs : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n => WeilExplicitRightSideV1 (AC (gs ψr ψi (s n)))) atTop
      (𝓝 (WeilExplicitRightSideV1 (AC (g1 ψr ψi)))) := by
  obtain ⟨Mr, Lr, hMr0, hLr0, hur⟩ := dil_uniform hψr hlr hrr
  obtain ⟨Mi, Li, hMi0, hLi0, hui⟩ := dil_uniform hψi hli hri
  have hs0 : ∀ n, 0 < s n := fun n => by linarith [hs1 n]
  set K := (Lr + Li) * Real.exp (-a)
  have hK : ∀ n x y, ‖gs ψr ψi (s n) x - gs ψr ψi (s n) y‖ ≤ K * |x - y| := by
    intro n x y
    have e : gs ψr ψi (s n) x - gs ψr ψi (s n) y =
        ((mulPacket (dil ψr (s n)) x - mulPacket (dil ψr (s n)) y : ℝ) : ℂ) +
        ((mulPacket (dil ψi (s n)) x - mulPacket (dil ψi (s n)) y : ℝ) : ℂ) * I := by
      simp only [gs]; push_cast; ring
    rw [e]
    refine (norm_comb _ _).trans ?_
    have h1 := packet_lip hLr0 (dil_zero_left hψr hlr hrr ha (hs0 n) (hs2 n))
      (hur (s n) (hs1 n) (hs2 n)).2 x y
    have h2 := packet_lip hLi0 (dil_zero_left hψi hli hri ha (hs0 n) (hs2 n))
      (hui (s n) (hs1 n) (hs2 n)).2 x y
    calc _ ≤ Lr * Real.exp (-a) * |x - y| + Li * Real.exp (-a) * |x - y| := add_le_add h1 h2
      _ = K * |x - y| := by simp only [K]; ring
  refine AEGIS.AutocorrelationContinuityV1.tendsto_explicit_AC (Real.exp_pos a)
    (Real.exp_le_exp.mpr (ha.trans hb)) (fun n => continuous_of_lip (hK n)) ?_ (S := Mr + Mi) ?_ hK ?_
  · intro n x hx
    simp only [gs]
    rw [packet_zero (dil_zero_left hψr hlr hrr ha (hs0 n) (hs2 n))
        (dil_zero_right hψr hlr hrr hb (hs0 n) (hs2 n)) hx,
      packet_zero (dil_zero_left hψi hli hri ha (hs0 n) (hs2 n))
        (dil_zero_right hψi hli hri hb (hs0 n) (hs2 n)) hx]
    simp
  · intro n x
    refine (norm_comb _ _).trans (add_le_add ?_ ?_)
    · exact packet_bound hMr0 (hur (s n) (hs1 n) (hs2 n)).1 x
    · exact packet_bound hMi0 (hui (s n) (hs1 n) (hs2 n)).1 x
  · intro x
    simp only [gs, g1]
    exact ((Complex.continuous_ofReal.tendsto _).comp
        (mulPacket_tendsto (dil_tendsto hψr hs) x)).add
      (((Complex.continuous_ofReal.tendsto _).comp
        (mulPacket_tendsto (dil_tendsto hψi hs) x)).mul_const I)

end AEGIS.DilationConvergenceV1

#print axioms AEGIS.DilationConvergenceV1.tendsto_explicit_dilated
