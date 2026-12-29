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

import WeilLogChangeOfVariablesV1

/-!
Uniform bounds for the dilated moment-killer packets
`x ↦ mulPacket (momentKiller (u ↦ ψ (u / s))) x`, `s ∈ [1/2, 1]`.
-/

open Set Filter Topology
open scoped ContDiff
open AEGIS.WeilMomentKillerConstructionV1 AEGIS.WeilLogChangeOfVariablesV1

namespace AEGIS.DilationBoundsV1

lemma log_lip {c p q : ℝ} (hc : 0 < c) (hp : c ≤ p) (hq : c ≤ q) :
    |Real.log p - Real.log q| ≤ |p - q| / c := by
  have key : ∀ p q : ℝ, c ≤ p → c ≤ q → q ≤ p → Real.log p - Real.log q ≤ (p - q) / c := by
    intro p q hp hq hqp
    have hq0 : 0 < q := lt_of_lt_of_le hc hq
    have hp0 : 0 < p := lt_of_lt_of_le hc hp
    rw [← Real.log_div hp0.ne' hq0.ne']
    calc Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = (p - q) / q := by field_simp
      _ ≤ (p - q) / c := div_le_div_of_nonneg_left (by linarith) hc hq
  rcases le_total q p with h | h
  · rw [abs_of_nonneg (by linarith [Real.log_le_log (lt_of_lt_of_le hc hq) h]),
      abs_of_nonneg (by linarith)]
    exact key p q hp hq h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.log_le_log (lt_of_lt_of_le hc hp) h]),
      abs_sub_comm, abs_of_nonneg (by linarith)]
    exact key q p hq hp h

lemma packet_eq_clamp {φ : ℝ → ℝ} {a : ℝ} (hl : ∀ u, u ≤ a → φ u = 0) (x : ℝ) :
    mulPacket φ x = φ (Real.log (max x (Real.exp a))) := by
  unfold mulPacket
  rcases le_total (Real.exp a) x with h | h
  · rw [max_eq_left h, if_pos (lt_of_lt_of_le (Real.exp_pos a) h)]
  · rw [max_eq_right h, Real.log_exp, hl a le_rfl]
    split_ifs with hx
    · exact hl _ (by rw [← Real.log_exp a]; exact Real.log_le_log hx h)
    · rfl

lemma packet_lip {φ : ℝ → ℝ} {a L : ℝ} (hL : 0 ≤ L) (hl : ∀ u, u ≤ a → φ u = 0)
    (hlip : ∀ u v, |φ u - φ v| ≤ L * |u - v|) (x y : ℝ) :
    |mulPacket φ x - mulPacket φ y| ≤ L * Real.exp (-a) * |x - y| := by
  rw [packet_eq_clamp hl, packet_eq_clamp hl]
  have hc := Real.exp_pos a
  calc _ ≤ L * |Real.log (max x (Real.exp a)) - Real.log (max y (Real.exp a))| := hlip _ _
    _ ≤ L * (|max x (Real.exp a) - max y (Real.exp a)| / Real.exp a) :=
        mul_le_mul_of_nonneg_left (log_lip hc (le_max_right _ _) (le_max_right _ _)) hL
    _ ≤ L * (|x - y| / Real.exp a) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y (Real.exp a)) hc.le) hL
    _ = L * Real.exp (-a) * |x - y| := by rw [Real.exp_neg]; ring

lemma packet_zero {φ : ℝ → ℝ} {a b : ℝ} (hl : ∀ u, u ≤ a → φ u = 0)
    (hr : ∀ u, b ≤ u → φ u = 0) {x : ℝ} (hx : x < Real.exp a ∨ Real.exp b < x) :
    mulPacket φ x = 0 := by
  unfold mulPacket
  split_ifs with h0
  · rcases hx with hx | hx
    · exact hl _ (by rw [← Real.log_exp a]; exact (Real.log_lt_log h0 hx).le)
    · exact hr _ (by rw [← Real.log_exp b]; exact (Real.log_lt_log (Real.exp_pos b) hx).le)
  · rfl

lemma packet_bound {φ : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u, |φ u| ≤ M) (x : ℝ) :
    |mulPacket φ x| ≤ M := by
  unfold mulPacket; split_ifs
  · exact hM _
  · simpa using hM0

/-- Explicit form of the dilated moment-killer. -/
noncomputable def dil (ψ : ℝ → ℝ) (s u : ℝ) : ℝ :=
  deriv ψ (u / s) / s + deriv (deriv ψ) (u / s) / s ^ 2

lemma hasDerivAt_comp_div (F : ℝ → ℝ) (hF : Differentiable ℝ F) (s u : ℝ) :
    HasDerivAt (fun v => F (v / s)) (deriv F (u / s) / s) u := by
  have h1 : HasDerivAt (fun v : ℝ => v / s) (1 / s) u := (hasDerivAt_id u).div_const s
  exact ((hF (u / s)).hasDerivAt.comp u h1).congr_deriv (by ring)

lemma momentKiller_dil {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (s : ℝ) :
    momentKiller (fun u => ψ (u / s)) = dil ψ s := by
  have d1 : deriv (fun v => ψ (v / s)) = fun v => deriv ψ (v / s) / s := by
    funext v; exact (hasDerivAt_comp_div ψ (differentiable_self hψ) s v).deriv
  have d2 : deriv (fun v => deriv ψ (v / s) / s) = fun v => deriv (deriv ψ) (v / s) / s ^ 2 := by
    funext v
    have := (hasDerivAt_comp_div (deriv ψ) (differentiable_deriv hψ) s v).div_const s
    rw [this.deriv]; ring
  funext u; simp only [momentKiller, d1, d2, dil]

lemma deriv_zero_left {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {a : ℝ} (hl : ∀ t, t ≤ a → F t = 0) :
    ∀ t, t ≤ a → deriv F t = 0 := by
  have hc : IsClosed {t | deriv F t = 0} :=
    isClosed_eq (contDiff_deriv hF).continuous continuous_const
  have hsub : Iio a ⊆ {t | deriv F t = 0} := fun t (ht : t < a) => by
    have : F =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun y (hy : y < a) => hl y hy.le
    simp [this.deriv_eq]
  intro t ht
  exact (hc.closure_subset_iff.mpr hsub) (by rw [closure_Iio]; exact ht)

lemma deriv_zero_right {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) {b : ℝ} (hr : ∀ t, b ≤ t → F t = 0) :
    ∀ t, b ≤ t → deriv F t = 0 := by
  have hc : IsClosed {t | deriv F t = 0} :=
    isClosed_eq (contDiff_deriv hF).continuous continuous_const
  have hsub : Ioi b ⊆ {t | deriv F t = 0} := fun t (ht : b < t) => by
    have : F =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds ht) fun y (hy : b < y) => hr y hy.le
    simp [this.deriv_eq]
  intro t ht
  exact (hc.closure_subset_iff.mpr hsub) (by rw [closure_Ioi]; exact ht)

section Uniform
variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ}
  (hl : ∀ t, t ≤ a → ψ t = 0) (hr : ∀ t, b ≤ t → ψ t = 0)
include hψ hl hr

lemma hasCompactSupport_of_vanish : HasCompactSupport ψ := by
  refine HasCompactSupport.of_support_subset_isCompact (K := Icc a b) isCompact_Icc ?_
  intro t ht
  by_contra hn
  simp only [mem_Icc, not_and_or, not_le] at hn
  rcases hn with h | h
  · exact ht (hl t h.le)
  · exact ht (hr t h.le)

lemma dil_zero_left (ha : a ≤ 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∀ u, u ≤ a → dil ψ s u = 0 := by
  intro u hu
  have h1 : u / s ≤ a := by
    rw [div_le_iff₀ hs0]; nlinarith
  have d1 := deriv_zero_left hψ hl
  have d2 := deriv_zero_left (contDiff_deriv hψ) d1
  simp [dil, d1 _ h1, d2 _ h1]

lemma dil_zero_right (hb : 0 ≤ b) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∀ u, b ≤ u → dil ψ s u = 0 := by
  intro u hu
  have h1 : b ≤ u / s := by
    rw [le_div_iff₀ hs0]; nlinarith
  have d1 := deriv_zero_right hψ hr
  have d2 := deriv_zero_right (contDiff_deriv hψ) d1
  simp [dil, d1 _ h1, d2 _ h1]

/-- A uniform sup bound and a uniform Lipschitz constant for `dil ψ s`, `s ∈ [1/2, 1]`. -/
lemma dil_uniform : ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ s, 1 / 2 ≤ s → s ≤ 1 →
    (∀ u, |dil ψ s u| ≤ M) ∧ (∀ u v, |dil ψ s u - dil ψ s v| ≤ L * |u - v|) := by
  have hc := hasCompactSupport_of_vanish hψ hl hr
  have hc1 : HasCompactSupport (deriv ψ) := hc.deriv
  have hc2 : HasCompactSupport (deriv (deriv ψ)) := hc1.deriv
  obtain ⟨M1, hM1⟩ := (contDiff_deriv hψ).continuous.bounded_above_of_compact_support hc1
  obtain ⟨M2, hM2⟩ :=
    (contDiff_deriv (contDiff_deriv hψ)).continuous.bounded_above_of_compact_support hc2
  obtain ⟨L1, hL1⟩ := (contDiff_deriv hψ).lipschitzWith_of_hasCompactSupport hc1 (by simp)
  obtain ⟨L2, hL2⟩ :=
    (contDiff_deriv (contDiff_deriv hψ)).lipschitzWith_of_hasCompactSupport hc2 (by simp)
  have hM10 : 0 ≤ M1 := le_trans (norm_nonneg _) (hM1 0)
  have hM20 : 0 ≤ M2 := le_trans (norm_nonneg _) (hM2 0)
  refine ⟨2 * M1 + 4 * M2, 4 * L1 + 8 * L2, by positivity, by positivity, fun s hs hs1 => ⟨?_, ?_⟩⟩
  · intro u
    have hs0 : 0 < s := by linarith
    have i1 : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    have i2 : (s ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    simp only [dil, div_eq_mul_inv]
    have e1 : |deriv ψ (u * s⁻¹)| ≤ M1 := by simpa [Real.norm_eq_abs] using hM1 (u * s⁻¹)
    have e2 : |deriv (deriv ψ) (u * s⁻¹)| ≤ M2 := by simpa [Real.norm_eq_abs] using hM2 (u * s⁻¹)
    calc _ ≤ |deriv ψ (u * s⁻¹) * s⁻¹| + |deriv (deriv ψ) (u * s⁻¹) * (s ^ 2)⁻¹| := abs_add_le _ _
      _ = |deriv ψ (u * s⁻¹)| * s⁻¹ + |deriv (deriv ψ) (u * s⁻¹)| * (s ^ 2)⁻¹ := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs0), abs_of_pos (inv_pos.mpr (pow_pos hs0 2))]
      _ ≤ M1 * 2 + M2 * 4 := by
          gcongr
      _ = _ := by ring
  · intro u v
    have hs0 : 0 < s := by linarith
    have i1 : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs0 (by norm_num)]; linarith
    have i2 : (s ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    have l1 := hL1.dist_le_mul (u / s) (v / s)
    have l2 := hL2.dist_le_mul (u / s) (v / s)
    rw [Real.dist_eq, Real.dist_eq] at l1 l2
    have hq : |u / s - v / s| = |u - v| * s⁻¹ := by
      rw [← sub_div, abs_div, abs_of_pos hs0, div_eq_mul_inv]
    rw [hq] at l1 l2
    have hL10 : (0:ℝ) ≤ L1 := L1.2
    have hL20 : (0:ℝ) ≤ L2 := L2.2
    have huv := abs_nonneg (u - v)
    simp only [dil]
    calc _ = |(deriv ψ (u / s) - deriv ψ (v / s)) * s⁻¹ +
          (deriv (deriv ψ) (u / s) - deriv (deriv ψ) (v / s)) * (s ^ 2)⁻¹| := by
            congr 1; field_simp; ring
      _ ≤ |deriv ψ (u / s) - deriv ψ (v / s)| * s⁻¹ +
          |deriv (deriv ψ) (u / s) - deriv (deriv ψ) (v / s)| * (s ^ 2)⁻¹ := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs0), abs_of_pos (inv_pos.mpr (pow_pos hs0 2))]
      _ ≤ (L1 * (|u - v| * s⁻¹)) * s⁻¹ + (L2 * (|u - v| * s⁻¹)) * (s ^ 2)⁻¹ := by
            gcongr
      _ ≤ (L1 * (|u - v| * 2)) * 2 + (L2 * (|u - v| * 2)) * 4 := by
            gcongr
      _ = (4 * L1 + 8 * L2) * |u - v| := by ring

end Uniform

lemma dil_tendsto {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {s : ℕ → ℝ}
    (hs : Tendsto s atTop (𝓝 1)) (u : ℝ) :
    Tendsto (fun n => dil ψ (s n) u) atTop (𝓝 (momentKiller ψ u)) := by
  have hq : Tendsto (fun n => u / s n) atTop (𝓝 u) := by
    have := (tendsto_const_nhds (x := u)).div hs one_ne_zero
    rw [div_one] at this; exact this
  have h1 := ((contDiff_deriv hψ).continuous.tendsto u).comp hq
  have h2 := ((contDiff_deriv (contDiff_deriv hψ)).continuous.tendsto u).comp hq
  have := (h1.div hs one_ne_zero).add (h2.div (hs.pow 2) (by norm_num))
  simpa [momentKiller, dil] using this

end AEGIS.DilationBoundsV1

#print axioms AEGIS.DilationBoundsV1.packet_lip
#print axioms AEGIS.DilationBoundsV1.momentKiller_dil
#print axioms AEGIS.DilationBoundsV1.dil_uniform
#print axioms AEGIS.DilationBoundsV1.dil_tendsto
