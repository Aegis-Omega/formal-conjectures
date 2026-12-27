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
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

/-
Copyright 2026 Anthropic, PBC.
Licensed under Apache 2.0. Modified for AEGIS on 21 Dec 2026.
Source: Levent Alpöge's proof, readable edition by Anthropic, PBC, at
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
Adapted from Lib/Analytic/PrimeNumberTheorem/{LFunctionGrowth,ZeroFreeRegion}.
-/
public import FormalConjecturesUtil.AegisQ20.Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
public import FormalConjecturesUtil.AegisQ20.AegisLandauRowsV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Fixed conductor. Keep the constants instead of paying powers of the logarithm.

On the far region use one fixed radius for each character throughout the
argument. This removes five powers from the comparison of the Dirichlet
series with the regularized functions. The three-lines theorem actually
gives linear growth, and the derivative then costs only two powers.
-/
noncomputable section
open New Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
  HadamardThreeLines
namespace AegisOmega.FixedRegion
variable {N : ℕ} [NeZero N]
section
variable (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

open scoped Classical in
lemma growth (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 * rexp l) : ‖regularL χ s‖ ≤ 2000000000 * l := by
  -- Apply the three-lines theorem to `g(z) = 𝖿_χ(z) / (z - s + 2)` on the strip
  -- `a ≤ re z ≤ a + 1 / 3` whose right edge lies at `re s + 2 / l ≥ 1 + 1 / l`. The left edge,
  -- where `|g| ≤ e^(3 l)`, has the weight `6 / l` at `s`. The denominator makes `g` bounded; it
  -- has modulus at least `1` on the strip and is `2` at `s`.
  have inv_pos : 0 < 1 / l := by positivity
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  set a : ℝ := s.re + 2 * (1 / l) - 1 / 3 with ha
  let g (z : ℂ) : ℂ := regularL χ z / (z - (s - 2))
  have denom_ge (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z - (s - 2)‖ :=
    le_trans (by simp; linarith) (re_le_norm _)
  have g_le_exp_cube (z : ℂ) (hz : a ≤ z.re) : ‖g z‖ ≤ rexp l ^ 3 := by
    have h_denom : 1 ≤ ‖z - (s - 2)‖ := denom_ge z hz
    have hz_norm : ‖z‖ ≤ 4 * rexp l * ‖z - (s - 2)‖ := by
      nlinarith [norm_le_norm_sub_add z (s - 2), norm_sub_le s 2, Complex.norm_two]
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc
      ‖regularL χ z‖ ≤ 1 + 4 * N * ‖z‖ := norm_regularL_le_linear χ (by linarith)
      _ ≤ 1 * ‖z - (s - 2)‖ + 4 * rexp l * (4 * rexp l * ‖z - (s - 2)‖) := by
        gcongr
        linarith
      _ = (1 + 16 * rexp l ^ 2) * ‖z - (s - 2)‖ := by ring
      _ ≤ rexp l ^ 3 * ‖z - (s - 2)‖ := by
        gcongr
        nlinarith [sq_nonneg (rexp l), mul_le_mul exp_ge exp_ge]
  have right_edge (z : ℂ) (hz : z.re = a + 1 / 3) : ‖g z‖ ≤ 1 + l := by
    have hz_norm : 0 < ‖z‖ := by linarith [re_le_norm z]
    calc
      ‖g z‖ ≤ ‖regularL χ z‖ :=
        (norm_div _ _).trans_le (div_le_self (norm_nonneg _) (denom_ge z (by linarith)))
      _ ≤ ‖LSeries (χ ·) z‖ / ‖z‖ * ‖z‖ := by
        rw [regularL_eq χ (by linarith), norm_mul, norm_div]
        gcongr
        exact norm_sub_ite_le (by linarith)
      _ = ‖LSeries (χ ·) z‖ := div_mul_cancel₀ _ hz_norm.ne'
      _ ≤ 1 + l := by
        have h_re_right : 1 + 1 / l ≤ z.re := by linarith
        exact norm_LSeries_char_le χ (by linarith) h_re_right
  have g_diff : DiffContOnCl ℂ g (verticalStrip a (a + 1 / 3)) := by
    refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by linarith)] at hz
    obtain ⟨hz_left, -⟩ : a ≤ z.re ∧ z.re ≤ a + 1 / 3 := hz
    have hz_pos : 0 < z.re := by linarith
    have h_denom : z - (s - 2) ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (denom_ge z hz_left))
    exact ((differentiableAt_regularL χ hz_pos).fun_div (by fun_prop)
      h_denom).differentiableWithinAt
  have weight : (s.re - a) / (a + 1 / 3 - a) = 1 - 6 / l := by rw [ha]; ring
  have three_lines : ‖g s‖ ≤ (rexp l ^ 3) ^ (1 - (1 - 6 / l)) * (1 + l) ^ (1 - 6 / l) := by
    have hs_strip : s ∈ verticalClosedStrip a (a + 1 / 3) := ⟨by linarith, by linarith⟩
    have g_bdd : BddAbove ((norm ∘ g) '' verticalClosedStrip a (a + 1 / 3)) :=
      ⟨rexp l ^ 3, forall_mem_image.2 fun z ⟨hz, _⟩ ↦ g_le_exp_cube z hz⟩
    rw [← weight]
    exact norm_le_interp_of_mem_verticalClosedStrip' (by linarith) hs_strip g_diff g_bdd
      (fun z hz ↦ g_le_exp_cube z hz.ge) right_edge
  have left_factor : (rexp l ^ 3) ^ (1 - (1 - 6 / l)) ≤ 3 ^ 18 := by
    have h_exp : ((3 : ℕ) * l) * (1 - (1 - 6 / l)) = (18 : ℕ) * 1 := by field
    rw [← Real.exp_nat_mul, ← Real.exp_mul, h_exp, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_nonneg 1) exp_one_lt_three.le 18
  have right_factor : (1 + l) ^ (1 - 6 / l) ≤ 1 + l :=
    rpow_le_self_of_one_le (by linarith) (sub_le_self 1 (by positivity))
  calc
    ‖regularL χ s‖ = 2 * ‖g s‖ := by simp [g, mul_div_cancel₀]
    _ ≤ 2 * (3 ^ 18 * (1 + l)) := by grw [three_lines, left_factor, right_factor]
    _ ≤ 2000000000 * l := by linarith


lemma derivative (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l / 2 ≤ s.re)
    (h_norm : ‖s‖ ≤ 2 * rexp l) : ‖deriv (regularL χ) s‖ ≤ 4000000000 * l ^ 2 := by
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have disc (z : ℂ) (hz : z ∈ closedBall s (1 / l / 2)) :
      1 - 1 / l ≤ z.re ∧ ‖z‖ ≤ 3 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    exact ⟨by linarith [neg_le_of_abs_le (abs_re_le_norm (z - s)), sub_re z s],
      by linarith [norm_le_norm_sub_add z s, add_one_le_exp l]⟩
  have h_diff : DiffContOnCl ℂ (regularL χ) (ball s (1 / l / 2)) :=
    DifferentiableOn.diffContOnCl_ball (fun z hz ↦ (differentiableAt_regularL χ
      (by linarith [(disc z hz).1])).differentiableWithinAt) subset_rfl
  have h_sphere (z : ℂ) (hz : z ∈ sphere s (1 / l / 2)) : ‖regularL χ z‖ ≤ (2000000000 * l) := by
    obtain ⟨hz_re, hz_norm⟩ := disc z (sphere_subset_closedBall hz)
    exact growth χ hl hN hz_re hz_norm
  calc
    _ ≤ (2000000000 * l) / (1 / l / 2) :=
      norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) h_diff h_sphere
    _ = 4000000000 * l ^ 2 := by field


end

lemma product341 (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    {T : ℝ} (hT : 1 ≤ T) (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : χ ^ 2 = 1 → 1 / T ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 3 ≤ (256 * T ^ 5 * 2000000000) * l * ‖regularL χ s‖ ^ 4 := by
  have hl_one : 1 ≤ l := by linarith
  -- the three points are `re s`, `s` and `s₂ = re s + 2 i im s`
  let s₂ : ℂ := s + s.im * I
  have re_s₂ : s₂.re = s.re := by simp [s₂]
  have norm_s₂ : ‖s₂‖ ≤ 3 * rexp l := by
    have h_im : ‖s.im * I‖ ≤ ‖s‖ := by simpa using abs_im_le_norm s
    linarith [norm_add_le s (s.im * I)]
  have dist_s₂ : ‖s - 1‖ ≤ ‖s₂ - 1‖ := by
    have h_sq : ‖s₂ - 1‖ ^ 2 = ‖s - 1‖ ^ 2 + 3 * s.im ^ 2 := by
      have im_s₂ : s₂.im = 2 * s.im := by simp [s₂, two_mul]
      simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, re_s₂, im_s₂, one_im]
      ring
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg s.im])
  have product : 1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ^ 3 * ‖LSeries (χ ·) s‖ ^ 4 *
      ‖LSeries ((χ ^ 2) ·) s₂‖ := by
    have at_re : (1 : ℂ) + (s.re - 1 : ℝ) = s.re := by simp
    have at_s : s.re + I * s.im = s := by rw [mul_comm, re_add_im]
    have at_s₂ : s.re + 2 * I * s.im = s₂ := by linear_combination at_s
    simpa only [at_re, at_s, at_s₂, norm_mul, norm_pow, ge_iff_le] using
      χ.norm_LSeries_product_ge_one (by linarith : 0 < s.re - 1) s.im
  have trivial_char_le : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := calc
    _ ≤ 1 + 1 / η := norm_LSeries_char_le 1 (one_div_pos.2 hη) (by simpa using h_re)
    _ ≤ 1 / η + 1 / η := by linarith [one_le_one_div hη hη_le]
    _ = 2 / η := by ring
  have char_le : ‖LSeries (χ ·) s‖ ≤ 2 * T * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ (by linarith) hT fun hχ ↦ h_far (by simp [hχ])
  have sq_char_le : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * T * (2000000000 * l) := by
    have h_far₂ : χ ^ 2 = 1 → 1 / T ≤ ‖s₂ - 1‖ := fun hχ ↦ (h_far hχ).trans dist_s₂
    have re_s₂_ge : 1 - 1 / l ≤ s₂.re := by linarith [one_div_pos.2 (one_pos.trans_le hl_one)]
    grw [norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by linarith) hT h_far₂,
      growth (χ ^ 2) hl hN re_s₂_ge norm_s₂]
  calc η ^ 3 ≤ η ^ 3 * ((2 / η) ^ 3 * (2 * T * ‖regularL χ s‖) ^ 4 * (2 * T * (2000000000 * l))) := by
        grw [← trivial_char_le, ← char_le, ← sq_char_le, ← product, mul_one]
    _ = (256 * T ^ 5 * 2000000000) * l * ‖regularL χ s‖ ^ 4 := by field

open scoped Classical in
/-- A fixed constant K, any larger constant, or even K = l, is permitted. -/
theorem regular_lower (χ : DirichletCharacter ℂ N) {s : ℂ} {l T K : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (hT : 1 ≤ T)
    (h₁ : 1 ≤ K) (hk : (256 * T ^ 5 * 2000000000) * 24000000000 ^ 4 ≤ K)
    (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / (K * l ^ 9) ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    24000000000 / (K * l ^ 7) ≤ ‖regularL χ s‖ := by
  have hl_one : 1 ≤ l := by linarith
  by_cases! h_far : χ ^ 2 = 1 → 1 / T ≤ ‖s - 1‖
  · have hη_le : 1 / (K * l ^ 9) ≤ 1 :=
      div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hl_one)) (by positivity)
    let C := 256 * T ^ 5 * 2000000000
    have h_mul : C * l * (24000000000 / (K * l ^ 7)) ^ 4 ≤ C * l * ‖regularL χ s‖ ^ 4 := calc
      _ = (C * 24000000000 ^ 4) / (K^4 * l^27) := by field
      _ ≤ K / (K^4 * l^27) := div_le_div_of_nonneg_right hk (by positivity)
      _ = (1 / (K * l ^ 9)) ^ 3 := by field
      _ ≤ _ := product341 χ hT hl hN (by positivity) hη_le h_far h_re h_norm
    exact le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg _)
      (le_of_mul_le_mul_left h_mul (by unfold C; positivity))
  · obtain ⟨_, h_close⟩ : χ ^ 2 = 1 ∧ ‖s - 1‖ < 1 / T := h_far
    refine le_trans ?_ (h_near s h_close.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact ht.trans ((le_self_pow₀ hl_one (by norm_num : 7 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h₁))

lemma regular (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    {T K : ℝ} (hT : 1 ≤ T)
    (h₁ : 1 ≤ K) (hk : (256 * T ^ 5 * 2000000000) * 24000000000 ^ 4 ≤ K)
    (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / (K * l ^ 9) ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ (K * l ^ 9) := by
  have hl_pos : 0 < l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / (K * l ^ 9)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / (K * l ^ 9) ≤ 1 / l ^ 9 :=
      one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) h₁)
    _ ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 4000000000 * l ^ 2 :=
    derivative χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 8000000000 / (K * l ^ 7) := calc
    _ ≤ 4000000000 * l ^ 2 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 8000000000 / (K * l ^ 7) := by
      rw [dist_v]
      field
  have large_v : 24000000000 / (K * l ^ 7) ≤ ‖regularL χ v‖ :=
    regular_lower χ hl hN hT h₁ hk ht h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 16000000000 / (K * l ^ 7) ≤ ‖regularL χ s‖ := calc
    _ = 24000000000 / (K * l ^ 7) - 8000000000 / (K * l ^ 7) := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  refine ⟨norm_pos_iff.1 (lt_of_lt_of_le (by positivity) large_s), ?_⟩
  calc ‖logDeriv (regularL χ) s‖ ≤ 4000000000 * l ^ 2 / (16000000000 / (K * l ^ 7)) := by
        grw [logDeriv_apply, norm_div, deriv_le s hs_mem, ← large_s]
    _ = (K * l ^ 9) / 4 := by field
    _ ≤ (K * l ^ 9) := div_le_self (by positivity) (by norm_num)

open scoped Classical in
lemma entire (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    {T K : ℝ} (hT : 1 ≤ T)
    (h₁ : 1 ≤ K) (hk : (256 * T ^ 5 * 2000000000) * 24000000000 ^ 4 ≤ K)
    (ht : 24000000000 * T ≤ l)
    (h_near : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / T → 1 / T ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / (K * l ^ 9) ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * (K * l ^ 9) := by
  have two_le : 2 ≤ (K * l ^ 9) := by
    exact le_trans (by linarith : 2 ≤ l)
      ((le_self_pow₀ (by linarith : 1 ≤ l) (by norm_num : 9 ≠ 0)).trans
        (le_mul_of_one_le_left (by positivity) h₁))
  obtain ⟨h_ne, h_bound⟩ := regular χ hl hN hT h₁ hk ht h_near h_re h_norm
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
      logDeriv_div s h_entire hu (LandauRows.analyticAt_entireL χ s).differentiableAt u_diff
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

theorem fixed_region (χ : DirichletCharacter ℂ N) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ l : ℝ in atTop, ∀ K : ℝ, M ≤ K → ∀ s : ℂ,
      1 - 1 / (K * l ^ 9) ≤ s.re → ‖s‖ ≤ rexp l →
        entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * (K * l ^ 9) := by
  have inv_tendsto : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨T,hT,h_near⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (inv_tendsto.eventually (eventually_le_norm_regularL χ))).exists
  refine ⟨max 1 ((256 * T ^ 5 * 2000000000) * 24000000000 ^ 4), le_max_left .., ?_⟩
  filter_upwards [eventually_ge_atTop (10 ^ 10), eventually_ge_atTop (N : ℝ),
    eventually_ge_atTop (24000000000 * T)] with l hl hN ht K hK s
  exact entire χ hl (by linarith [add_one_le_exp l]) hT (max_le_iff.mp hK).1
    (max_le_iff.mp hK).2 ht h_near

theorem tenth (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 10 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 10 := by
  obtain ⟨M,_,h⟩ := fixed_region χ
  filter_upwards [eventually_ge_atTop M,h] with l hl hh
  rw [pow_succ' l 9]
  exact hh l hl

#print axioms fixed_region
#print axioms tenth
end AegisOmega.FixedRegion
end
