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
Local extension of the 4.33.1 sources, checked on the 4.34.1 fork.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

/-
Copyright 2026 Anthropic, PBC.
Licensed under Apache 2.0. Modified for AEGIS on 21 and 26 Dec 2026.
Source: Levent Alpöge's proof, readable edition by Anthropic, PBC, at
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
Adapted from Lib/Analytic/PrimeNumberTheorem/{LFunctionGrowth,ZeroFreeRegion}.
-/
public import FormalConjecturesUtil.AegisQ20.AegisFixedRegionV1
public import FormalConjecturesUtil.AegisQ20.AegisSixthHarmonicV1

@[expose] public section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# A seventh-power strip for the fixed conductor

Keep the original growth and derivative inputs. Use the harmonic product
at the same conductor. The weight check is 94*5 - 63 = 407 > 406 = 58*7.
-/
noncomputable section
open New Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
open AegisOmega.Harmonic
namespace AegisOmega.Seventh
variable {N : ℕ} [NeZero N]

private lemma higher (χ : DirichletCharacter ℂ N) {s : ℂ} {l T : ℝ}
    (hT : 1 ≤ T) (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (hs : 1 < s.re) (hn : ‖s‖ ≤ 3 / 2 * rexp l) (hf : 1 / T ≤ ‖s - 1‖)
    (k : ℕ) (hk : 1 ≤ k) (hh : k ≤ 6) :
    ‖LSeries ((χ ^ k) ·) (point s k)‖ ≤ 2 * T * (4000000000 * l) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh' : (k:ℝ) ≤ 6 := by exact_mod_cast hh
  have hh₁ : 1 < (point s k).re := by simpa using hs
  have him : (point s k).im = k * s.im := by simp [point]
  have hd : ‖s - 1‖ ≤ ‖point s k - 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_point, him, one_im, sub_zero]
    have hm : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk'
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg s.im)]
  have hdist : ‖point s k‖ ≤ 3 * rexp (2 * l) := by
    have h1 : ‖(s.re:ℂ)‖ ≤ ‖s‖ := by simpa using abs_re_le_norm s
    have h2 : ‖(k:ℂ)*I*s.im‖ ≤ 6 * ‖s‖ := by
      rw [norm_mul,norm_mul,Complex.norm_natCast,norm_I,mul_one,norm_real,Real.norm_eq_abs]
      exact mul_le_mul hh' (abs_im_le_norm s) (abs_nonneg _) (by norm_num)
    have he : 4 * rexp l ≤ rexp (2*l) := by
      rw [two_mul,Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp l]) (Real.exp_pos _).le
    unfold point
    linarith only [h1,h2,norm_add_le (s.re:ℂ) ((k:ℂ)*I*s.im),he,hn,norm_nonneg s]
  have hN' : (N:ℝ) ≤ rexp (2*l) := hN.trans (Real.exp_le_exp.mpr (by linarith))
  have hlow : 1 - 1/(2*l) ≤ (point s k).re := by
    linarith only [hh₁, one_div_pos.mpr (show 0 < 2*l by linarith)]
  have h₀ := norm_LSeries_le_mul_norm_regularL (χ ^ k) hh₁ hT (fun _ ↦ hf.trans hd)
  exact h₀.trans (mul_le_mul_of_nonneg_left
    ((FixedRegion.growth (χ ^ k) (by linarith) hN' hlow hdist).trans_eq (by ring)) (by positivity))

def cost (T : ℝ) := 2 ^ 58 * (2*T)^94 * (2*T*4000000000)^63

lemma product_bound (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    {T : ℝ} (hT : 1 ≤ T) (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : 1 / T ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 58 ≤ cost T * l ^ 63 * ‖regularL χ s‖ ^ 94 := by
  have hs : 1 < s.re := by linarith only [h_re,hη]
  have hp := Harmonic.product χ hs
  have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := calc
    _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη) (by simpa using h_re)
    _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη hη_le]
    _ = 2 / η := by ring
  have char_le : ‖LSeries (χ ·) s‖ ≤ 2 * T * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ hs hT (fun _ ↦ h_far)
  have h := higher χ hT hl hN hs h_norm h_far
  have h₂ := h 2 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  have h₆ := h 6 (by decide) (by decide)
  calc
    _ ≤ η ^ 58 * ((2 / η) ^ 58 * (2 * T * ‖regularL χ s‖) ^ 94 *
        (2 * T * (4000000000 * l)) ^ 49 * (2 * T * (4000000000 * l)) ^ 13 *
        (2 * T * (4000000000 * l))) := by
      refine le_mul_of_one_le_right (by positivity) (hp.trans ?_)
      grw [trivial_char_le,char_le,h₂,h₃,h₆]
    _ = _ := by
      unfold cost
      rw [div_pow]
      field_simp

theorem regular_lower (χ : DirichletCharacter ℂ N) {s : ℂ} {l T : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (hT : 1 ≤ T)
    (hk : cost T * 24000000000 ^ 94 ≤ l) (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / l ^ 7 ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    24000000000 / l ^ 5 ≤ ‖regularL χ s‖ := by
  have hl_one : 1 ≤ l := by linarith only [hl]
  rcases le_total (1 / T) ‖s-1‖ with hfar | hclose
  · have hη : 1 / l ^ 7 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl_one) (by positivity)
    have hb : cost T * l ^ 63 * (24000000000 / l ^ 5) ^ 94 ≤
        cost T * l ^ 63 * ‖regularL χ s‖ ^ 94 := calc
      _ = (cost T * 24000000000 ^ 94) / l ^ 407 := by field
      _ ≤ l / l ^ 407 := div_le_div_of_nonneg_right hk (by positivity)
      _ = (1 / l ^ 7) ^ 58 := by field
      _ ≤ _ := product_bound χ hT hl hN (by positivity) hη hfar h_re h_norm
    exact le_of_pow_le_pow_left₀ (by decide : 94 ≠ 0) (norm_nonneg _)
      (le_of_mul_le_mul_left hb (by unfold cost; positivity))
  · refine le_trans ?_ (h_near s hclose)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact ht.trans (le_self_pow₀ hl_one (by norm_num : 5 ≠ 0))

lemma regular (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    {T : ℝ} (hT : 1 ≤ T)
    (hk : cost T * 24000000000 ^ 94 ≤ l)
    (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 7 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 7 := by
  have hl_pos : 0 < l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 7
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 7 ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 4000000000 * l ^ 2 :=
    FixedRegion.derivative χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 8000000000 / l ^ 5 := calc
    _ ≤ 4000000000 * l ^ 2 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 8000000000 / l ^ 5 := by
      rw [dist_v]
      field
  have large_v : 24000000000 / l ^ 5 ≤ ‖regularL χ v‖ :=
    regular_lower χ hl hN hT hk ht h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 16000000000 / l ^ 5 ≤ ‖regularL χ s‖ := calc
    _ = 24000000000 / l ^ 5 - 8000000000 / l ^ 5 := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 4000000000 * l ^ 2 / (16000000000 / l ^ 5) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = l ^ 7 / 4 := by field
    _ ≤ l ^ 7 := div_le_self (by positivity) (by norm_num)

open scoped Classical in
lemma entire (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    {T : ℝ} (hT : 1 ≤ T)
    (hk : cost T * 24000000000 ^ 94 ≤ l)
    (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 7 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 7 := by
  have two_le : 2 ≤ l ^ 7 := by
    exact le_trans (by linarith : 2 ≤ l)
      (le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 7 ≠ 0))
  obtain ⟨h_ne, h_bound⟩ := regular χ hl hN hT hk ht h_near h_re h_norm
  -- `regularL χ` is `entireL χ` divided by the factor `u`, which is `s` or `1`
  let u (z : ℂ) : ℂ := if χ = 1 then z else 1
  have h_eq : regularL χ = fun z : ℂ ↦ entireL χ z / u z := by
    ext z
    by_cases hχ : χ = 1 <;> simp [regularL, u, hχ]
  obtain ⟨h_entire, hu⟩ : entireL χ s ≠ 0 ∧ u s ≠ 0 := by rwa [h_eq, div_ne_zero_iff] at h_ne
  have u_diff : DifferentiableAt ℂ u s := by by_cases hχ : χ = 1 <;> simp [u, hχ]
  have h_split : logDeriv (entireL χ) s = logDeriv (regularL χ) s + logDeriv u s := by
    have h_div : logDeriv (fun z : ℂ ↦ entireL χ z / u z) s =
        logDeriv (entireL χ) s - logDeriv u s :=
      logDeriv_div s h_entire hu (analyticAt_entireL χ s).differentiableAt u_diff
    rw [h_eq, h_div, sub_add_cancel]
  have u_bound : ‖logDeriv u s‖ ≤ 2 := by
    have hs_norm : 1 / 2 ≤ ‖s‖ := by
      linarith [re_le_norm s, one_div_le_one_div_of_le two_pos two_le]
    by_cases hχ : χ = 1
    · simpa [u, hχ] using (one_div_le (by linarith) two_pos).2 hs_norm
    · simp [u, hχ]
  refine ⟨h_entire, ?_⟩
  rw [h_split]
  linarith [norm_add_le (logDeriv (regularL χ) s) (logDeriv u s)]


/-- The entry height may depend on the character. The constant in the
width is exactly one, since there is one full power to absorb the cost. -/
theorem seventh (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 7 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 7 := by
  have inv_tendsto : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T,hT,h_near⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (inv_tendsto.eventually (eventually_le_norm_regularL χ))).exists
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (N : ℝ),
    eventually_ge_atTop (24000000000 * T), eventually_ge_atTop (cost T * 24000000000 ^ 94)]
    with l hl hN ht hk s
  exact entire χ hl (by linarith [add_one_le_exp l]) hT hk ht h_near

#print axioms regular_lower
#print axioms seventh
#print axioms product_bound
end AegisOmega.Seventh
end
