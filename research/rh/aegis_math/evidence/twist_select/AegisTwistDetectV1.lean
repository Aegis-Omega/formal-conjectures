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
import FormalConjecturesUtil.AegisQ20.AegisDirichletThetaV1

/-!
# AEGIS Ω TWIST-03: a zero of `L(s, χ)` forces mass in the theta tail

For a sequence `c` with `|c n| ≤ 1` let `θ_c` be its theta series of parity `j`
(`AegisOmega.Twist.thetaSeries`, TWIST-02) and put
`J(c, T) = ∫_{u > 1/T} (‖θ_c(u)‖ + ‖θ_{c μ}(u)‖) du / u` (`tailMass`).

`mass_lt_of_zero`: let `δ > 0` and `H` be fixed. For every large `T`, every primitive character
`χ ≠ 1` of parity `j` and conductor `q ≤ T²` whose `L`-function vanishes at a point of the box
`re s ≥ 1/2 + 9 δ`, `|im s| ≤ H` has `J(χ, T) > T ^ (2 δ)`.

Proof. Let `M(z) = ∫_{u > 1/T} u ^ (z - 3/2) θ_{χ μ}(u) du` (`cutMellin`), the truncation of the
Mellin integral of `Γ_j / L` (TWIST-02 `mellin_thetaSeries_moebius`), and
`Ψ = Γ_j L M - Γ_j²`. On `re z = 2` the cut part is `≤ 3 / T` and `|Γ_j L| ≤ 3`, so
`|Ψ| ≤ 9 / T`. On `re z = 1/2` the functional equation (TWIST-02 `integral_norm_thetaSeries_div`)
gives `|Γ_j L| ≤ 2 J`, and `|M| ≤ J`. If `J ≤ T ^ (2 δ)`, Hadamard's three-lines theorem bounds
`|Ψ(s)| = |Γ_j(s)|²` by `C T ^ (-2 δ)`, while `|Γ_j|` has a positive minimum on the box.

The plan is the one of grh-lean's `QuadraticTwist` (Alpöge et al.), which follows Jutila (1975) and
Heath-Brown (1995). The statements and proofs here are written for AEGIS. They use Mathlib and the
AEGIS TWIST-01/02 modules of PR #92, and no grh-lean constant.
-/

namespace AegisOmega.TwistDensity

open Complex MeasureTheory Set Filter Topology
open AegisOmega.Twist Complex.HadamardThreeLines

noncomputable section

/-- The tail mass `J_j(c, T) = ∫_{u > 1/T} (‖θ_c(u)‖ + ‖θ_{c μ}(u)‖) du / u`. -/
def tailMass (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u in Ioi T⁻¹, (‖thetaSeries j c u‖ +
    ‖thetaSeries j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)) u‖) / u

/-- The cut Mellin transform `M_j(c, T; s) = ∫_{u > 1/T} u ^ (s - 3/2) θ_{c μ}(u) du`. -/
def cutMellin (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) •
    thetaSeries j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)) u

variable {j : Fin 2} {c : ℕ → ℂ} {T : ℝ}

lemma setIntegral_norm_div_nonneg (f : ℝ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u in Ioi r, ‖f u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun u (hu : r < u) =>
    div_nonneg (norm_nonneg _) (hr.trans hu.le)

lemma tailMass_eq (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) :
    tailMass j c T = (∫ u in Ioi T⁻¹, ‖thetaSeries j c u‖ / u) +
      ∫ u in Ioi T⁻¹,
        ‖thetaSeries j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)) u‖ / u := by
  simp only [tailMass, add_div]
  exact integral_add (integrableOn_norm_thetaSeries_div hc (inv_pos.2 hT))
    (integrableOn_norm_thetaSeries_div (norm_mul_moebius_le_one hc) (inv_pos.2 hT))

lemma tailMass_nonneg (hT : 0 < T) : 0 ≤ tailMass j c T :=
  setIntegral_nonneg measurableSet_Ioi fun u (hu : T⁻¹ < u) =>
    div_nonneg (by positivity) ((inv_pos.2 hT).trans hu).le

/-- On `re z = 1/2` the factor `u ^ (z - 3/2)` has modulus `1 / u`. -/
lemma norm_cpow_of_re_half {z : ℂ} (hz : z.re = 2⁻¹) {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = u⁻¹ := by
  rw [norm_cpow_eq_rpow_re_of_pos hu]
  have hre : (z - 2⁻¹ - 1).re = -1 := by norm_num [hz]
  rw [hre, Real.rpow_neg_one]

lemma norm_setIntegral_cpow_smul_le {z : ℂ} (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r)
    (f : ℝ → ℂ) :
    ‖∫ u in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • f u‖ ≤ ∫ u in Ioi r, ‖f u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : r < u) => ?_
  rw [norm_smul, norm_cpow_of_re_half hz (hr.trans_lt hu), div_eq_inv_mul]

/-- On `re z = 1/2` the cut transform is at most the tail mass. -/
lemma norm_cutMellin_le (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) {z : ℂ} (hz : z.re = 2⁻¹) :
    ‖cutMellin j c T z‖ ≤ tailMass j c T := by
  rw [tailMass_eq hc hT]
  exact (norm_setIntegral_cpow_smul_le hz (inv_pos.2 hT).le _).trans
    (le_add_of_nonneg_left (setIntegral_norm_div_nonneg _ (inv_pos.2 hT).le))

/-- The cut transform is the Mellin transform of the theta function of `c μ` cut at `1 / T`. -/
lemma cutMellin_eq_mellin (hT : 0 < T) :
    cutMellin j c T = mellin ((Ioi T⁻¹).indicator
      (gaussianTheta j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)))) := by
  funext s
  have hsub : Ioi T⁻¹ ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (inv_pos.2 hT).le
  rw [mellin, cutMellin]
  have h_ind : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • (Ioi T⁻¹).indicator
      (gaussianTheta j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ))) t =
      (Ioi T⁻¹).indicator (fun t : ℝ => (t : ℂ) ^ (s - 1) •
        gaussianTheta j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)) t) t := by
    intro t
    by_cases ht : t ∈ Ioi T⁻¹
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  simp_rw [h_ind]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 hsub]
  exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : T⁻¹ < t) =>
    cpow_smul_thetaSeries s ((inv_pos.2 hT).trans ht)

/-- The cut transform is holomorphic in `re z > 0` and bounded on `1/2 ≤ re z ≤ 2`. -/
lemma cutMellin_differentiableOn_and_bounded (hc : ∀ n, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (cutMellin j c T) {z : ℂ | 0 < z.re} ∧
      ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖cutMellin j c T z‖ ≤ G := by
  rw [cutMellin_eq_mellin hT]
  refine mellin_differentiableOn_and_bounded (D := 3 * T) (fun t ht => ?_)
    (measurable_gaussianTheta.indicator measurableSet_Ioi)
  by_cases hcut : t ∈ Ioi T⁻¹
  · rw [indicator_of_mem hcut]
    have hbound := (summable_and_norm_gaussianTheta_le (j := j)
      (norm_mul_moebius_le_one hc) ht).2
    have htT : T⁻¹ < t := hcut
    have h1 : 1 / t ≤ T := by
      rw [div_le_iff₀ ht]
      have := mul_lt_mul_of_pos_left htT hT
      rw [mul_inv_cancel₀ hT.ne'] at this
      linarith
    calc ‖gaussianTheta j (fun n : ℕ => c n * (ArithmeticFunction.moebius n : ℂ)) t‖
        ≤ 3 * Real.exp (-t) / t := hbound
      _ = 3 * Real.exp (-t) * (1 / t) := by ring
      _ ≤ 3 * Real.exp (-t) * T := by gcongr
      _ = 3 * T * Real.exp (-t) := by ring
  · rw [indicator_of_notMem hcut, norm_zero]
    positivity

/-- On `re z = 2` the integrand of a theta transform is at most `3 e^{-u}`. -/
lemma norm_cpow_smul_thetaSeries_le_of_re_two (hc : ∀ n, ‖c n‖ ≤ 1) {z : ℂ} (hz : z.re = 2)
    {u : ℝ} (hu : 0 < u) :
    ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤ 3 * Real.exp (-u) := by
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hu]
  have hre : (z - 2⁻¹ - 1).re = 2⁻¹ := by norm_num [hz]
  have hs : u ^ (2⁻¹ : ℝ) = √u := by rw [Real.sqrt_eq_rpow, one_div]
  rw [hre, hs]
  have hsu : 0 < √u := Real.sqrt_pos.2 hu
  calc √u * ‖thetaSeries j c u‖ ≤ √u * (3 * Real.exp (-u) / √u) :=
        mul_le_mul_of_nonneg_left (norm_thetaSeries_le hc hu) hsu.le
    _ = 3 * Real.exp (-u) := by field_simp

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma integrableOn_exp_bound : IntegrableOn (fun u : ℝ => 3 * Real.exp (-u)) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).const_mul 3

/-- On `re z = 2`: `|Γ_j(z) L(z, χ) M(z) - Γ_j(z)²| ≤ 9 / T`. -/
lemma norm_mul_cutMellin_sub_le (hT : 0 < T) {z : ℂ} (hz : z.re = 2) :
    ‖gaussianMellin j z * χ.LFunction z * cutMellin j (fun n : ℕ => χ n) T z -
        gaussianMellin j z ^ 2‖ ≤ 9 / T := by
  have hz1 : 1 < z.re := by rw [hz]; norm_num
  have hχ1 : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one n
  have hχμ := norm_mul_moebius_le_one hχ1
  set F : ℝ → ℂ := fun u => (u : ℂ) ^ (z - 2⁻¹ - 1) •
    thetaSeries j (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) u with hF_def
  have hF : ∀ u : ℝ, 0 < u → ‖F u‖ ≤ 3 * Real.exp (-u) := fun u hu =>
    norm_cpow_smul_thetaSeries_le_of_re_two hχμ hz hu
  have hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)) :=
    ((measurable_ofReal.pow_const _).smul measurable_thetaSeries).aestronglyMeasurable
  have hF_int : IntegrableOn F (Ioi 0) :=
    integrableOn_exp_bound.mono' hFm (ae_restrict_of_forall_mem measurableSet_Ioi hF)
  -- `Γ_j / L - M` is the integral of `F` over `0 < u ≤ 1 / T`.
  have hsplit : (∫ u in Ioi (0 : ℝ), F u) = (∫ u in Ioc 0 T⁻¹, F u) + cutMellin j (χ ·) T z := by
    rw [← Ioc_union_Ioi_eq_Ioi (inv_pos.2 hT).le, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hF_int.mono_set Ioc_subset_Ioi_self)
      (hF_int.mono_set (Ioi_subset_Ioi (inv_pos.2 hT).le))]
    rfl
  have hhead : gaussianMellin j z / χ.LFunction z - cutMellin j (χ ·) T z =
      ∫ u in Ioc 0 T⁻¹, F u := by
    rw [← mellin_thetaSeries_moebius χ hz1, mellin, sub_eq_iff_eq_add]
    exact hsplit
  have hhead_le : ‖∫ u in Ioc 0 T⁻¹, F u‖ ≤ 3 * T⁻¹ := by
    have h := norm_setIntegral_le_of_norm_le_const (C := 3) (s := Ioc (0 : ℝ) T⁻¹)
      (μ := volume) (f := F) measure_Ioc_lt_top fun u hu => (hF u hu.1).trans (by
        have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hu.1.le)
        linarith)
    refine h.trans (le_of_eq ?_)
    simp [(inv_pos.2 hT).le]
  -- `|Γ_j L| ≤ 3` from the Mellin integral of `θ_χ`.
  have hprod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 3 := by
    rw [χ.LFunction_eq_LSeries hz1, ← mellin_thetaSeries hχ1 hz1, mellin]
    calc ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ => χ n) u‖
        ≤ ∫ u in Ioi (0 : ℝ), 3 * Real.exp (-u) :=
          norm_integral_le_of_norm_le integrableOn_exp_bound
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
              norm_cpow_smul_thetaSeries_le_of_re_two hχ1 hz hu)
      _ = 3 := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr fun h => by simp [h] at hz) hz1.le
  have hid : gaussianMellin j z * χ.LFunction z * cutMellin j (fun n : ℕ => χ n) T z -
      gaussianMellin j z ^ 2 = -(gaussianMellin j z * χ.LFunction z) *
        (gaussianMellin j z / χ.LFunction z - cutMellin j (χ ·) T z) := by
    field_simp
    ring
  rw [hid, norm_mul, norm_neg, hhead]
  calc ‖gaussianMellin j z * χ.LFunction z‖ * ‖∫ u in Ioc 0 T⁻¹, F u‖ ≤ 3 * (3 * T⁻¹) :=
        mul_le_mul hprod hhead_le (norm_nonneg _) (by norm_num)
    _ = 9 / T := by ring

/-- On `re z = 1/2`, for `χ ≠ 1` primitive of parity `j` and conductor `q ≤ T²`:
`|Γ_j(z) L(z, χ)| ≤ 2 J(χ, T)`. -/
lemma norm_mul_LFunction_le_tailMass (hχ : χ ≠ 1) (hpar : χ (-1) = (-1) ^ (j : ℕ))
    (hprim : χ.IsPrimitive) (hT : 0 < T) (hq : (q : ℝ) ≤ T ^ 2) {z : ℂ} (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * tailMass j (fun n : ℕ => χ n) T := by
  have hχ1 : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one n
  have hz0 : 0 < z.re := by rw [hz]; norm_num
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hsq : √(q : ℝ) ≤ T := Real.sqrt_le_iff.2 ⟨hT.le, hq⟩
  have hcut : T⁻¹ ≤ (√(q : ℝ))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hq0) hsq
  have hM := (hasMellin_thetaSeries_char hχ hpar hz0).2
  calc ‖gaussianMellin j z * χ.LFunction z‖
      = ‖∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ => χ n) u‖ := by
        rw [← hM, mellin]
    _ ≤ ∫ u in Ioi (0 : ℝ), ‖thetaSeries j (fun n : ℕ => χ n) u‖ / u :=
        norm_setIntegral_cpow_smul_le hz le_rfl _
    _ = 2 * ∫ u in Ioi (√(q : ℝ))⁻¹, ‖thetaSeries j (fun n : ℕ => χ n) u‖ / u :=
        integral_norm_thetaSeries_div hχ hpar hprim
    _ ≤ 2 * ∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ => χ n) u‖ / u :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set
          (integrableOn_norm_thetaSeries_div hχ1 (inv_pos.2 hT))
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : T⁻¹ < u) =>
            div_nonneg (norm_nonneg _) ((inv_pos.2 hT).trans hu).le)
          (Ioi_subset_Ioi hcut).eventuallyLE) (by norm_num)
    _ ≤ 2 * tailMass j (fun n : ℕ => χ n) T := by
        rw [tailMass_eq hχ1 hT]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (setIntegral_norm_div_nonneg _ (inv_pos.2 hT).le)) (by norm_num)

variable (j) in
/-- **Three lines.** There is `C` such that for `δ, T > 0` and `χ ≠ 1` primitive of parity `j` and
conductor `q ≤ T²` with `J(χ, T) ≤ T ^ (2 δ)`, every zero `s` of `L(s, χ)` with
`1/2 + 9 δ ≤ re s ≤ 1` has `|Γ_j(s)|² ≤ C T ^ (-2 δ)`. -/
theorem norm_sq_gaussianMellin_le_of_zero :
    ∃ C : ℝ, ∀ {δ T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < δ →
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ (j : ℕ) → 0 < T → (q : ℝ) ≤ T ^ 2 →
      tailMass j (fun n : ℕ => χ n) T ≤ T ^ (2 * δ) → χ.LFunction s = 0 →
      1 / 2 + 9 * δ ≤ s.re → s.re ≤ 1 → ‖gaussianMellin j s‖ ^ 2 ≤ C * T ^ (-(2 * δ)) := by
  obtain ⟨hΓd, G, hG⟩ := gaussianMellin_differentiableOn_and_bdd (j := j)
  refine ⟨9 + G ^ 2, fun {δ T q} _ {χ s} hδ hprim hχ hpar hT hq hJ hzero hre hre1 => ?_⟩
  set C : ℝ := 9 + G ^ 2 with hC_def
  have hC9 : 9 ≤ C := le_add_of_nonneg_right (sq_nonneg G)
  have hCpos : 0 < C := by linarith
  have hT1 : 1 ≤ T := by
    have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (NeZero.one_le)
    nlinarith
  have hχ1 : ∀ n : ℕ, ‖χ n‖ ≤ 1 := fun n => χ.norm_le_one n
  set Ψ : ℂ → ℂ := fun z => gaussianMellin j z * χ.LFunction z *
    cutMellin j (fun n : ℕ => χ n) T z - gaussianMellin j z ^ 2 with hΨ_def
  -- Bounds on the two lines.
  have hleft : ∀ z ∈ re ⁻¹' {(2⁻¹ : ℝ)}, ‖Ψ z‖ ≤ C * T ^ (4 * δ) := by
    intro z hz
    have hz' : z.re = 2⁻¹ := hz
    have hGz : ‖gaussianMellin j z‖ ≤ G := hG z (by rw [hz']; norm_num)
    have hprod := norm_mul_LFunction_le_tailMass hχ hpar hprim hT hq hz'
    have hcut := norm_cutMellin_le (j := j) hχ1 hT hz'
    have hT4 : T ^ (2 * δ) * T ^ (2 * δ) = T ^ (4 * δ) := by
      rw [← Real.rpow_add hT]; ring_nf
    have hone : 1 ≤ T ^ (4 * δ) := Real.one_le_rpow hT1 (by positivity)
    have hpos2 : 0 ≤ T ^ (2 * δ) := by positivity
    have hJ0 : 0 ≤ tailMass j (fun n : ℕ => χ n) T := tailMass_nonneg hT
    calc ‖Ψ z‖ ≤ ‖gaussianMellin j z * χ.LFunction z‖ * ‖cutMellin j (fun n : ℕ => χ n) T z‖ +
          ‖gaussianMellin j z‖ ^ 2 := by
          simp only [hΨ_def]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ (2 * T ^ (2 * δ)) * T ^ (2 * δ) + G ^ 2 := by
          have h1 : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * T ^ (2 * δ) :=
            hprod.trans (by linarith)
          have h2 : ‖cutMellin j (fun n : ℕ => χ n) T z‖ ≤ T ^ (2 * δ) := hcut.trans hJ
          have h3 : ‖gaussianMellin j z‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hGz 2
          have h4 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          linarith
      _ = 2 * T ^ (4 * δ) + G ^ 2 := by rw [mul_assoc, hT4]
      _ ≤ C * T ^ (4 * δ) := by
          rw [hC_def]; nlinarith [sq_nonneg G]
  have hright : ∀ z ∈ re ⁻¹' {(2 : ℝ)}, ‖Ψ z‖ ≤ C * T ^ (-1 : ℝ) := by
    intro z hz
    have hz' : z.re = 2 := hz
    calc ‖Ψ z‖ ≤ 9 / T := norm_mul_cutMellin_sub_le hT hz'
      _ = 9 * T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ C * T ^ (-1 : ℝ) := by gcongr
  -- Holomorphy and boundedness in the strip.
  obtain ⟨hMd, G₂, hG₂⟩ := cutMellin_differentiableOn_and_bounded (j := j) hχ1 hT
  obtain ⟨-, G₁, hG₁⟩ := mellin_differentiableOn_and_bounded (D := 3 * q * Real.exp 1)
    (f := gaussianTheta j fun n : ℕ => χ n)
    (fun t ht => (norm_gaussianTheta_char_le hχ hpar ht).trans_eq (by ring))
    measurable_gaussianTheta
  have hstrip_pos : ∀ z : ℂ, z.re ∈ Icc (2⁻¹ : ℝ) 2 → 0 < z.re := fun z hz =>
    lt_of_lt_of_le (by norm_num) hz.1
  have hΨd : DifferentiableOn ℂ Ψ {z : ℂ | 0 < z.re} := by
    have hL : DifferentiableOn ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    exact ((hΓd.mul hL).mul hMd).sub (hΓd.pow 2)
  have hdiff : DiffContOnCl ℂ Ψ (verticalStrip 2⁻¹ 2) := by
    refine DifferentiableOn.diffContOnCl (hΨd.mono ?_)
    rw [verticalStrip, closure_preimage_re, closure_Ioo (by norm_num)]
    exact fun z hz => hstrip_pos z hz
  have hbdd : BddAbove ((norm ∘ Ψ) '' verticalClosedStrip 2⁻¹ 2) := by
    refine ⟨G₁ * G₂ + G ^ 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z.re ∈ Icc (2⁻¹ : ℝ) 2 := hz
    have hGL : ‖gaussianMellin j z * χ.LFunction z‖ ≤ G₁ := by
      rw [← mellin_gaussianTheta_char hχ hpar (hstrip_pos z hz')]
      exact hG₁ z hz'
    have hG₁0 : 0 ≤ G₁ := (norm_nonneg _).trans hGL
    simp only [Function.comp, hΨ_def]
    calc ‖gaussianMellin j z * χ.LFunction z * cutMellin j (fun n : ℕ => χ n) T z -
          gaussianMellin j z ^ 2‖
        ≤ ‖gaussianMellin j z * χ.LFunction z‖ * ‖cutMellin j (fun n : ℕ => χ n) T z‖ +
          ‖gaussianMellin j z‖ ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_pow]
      _ ≤ G₁ * G₂ + G ^ 2 := by
          have h3 : ‖gaussianMellin j z‖ ^ 2 ≤ G ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hG z hz') 2
          have h4 := mul_le_mul hGL (hG₂ z hz') (norm_nonneg _) hG₁0
          linarith
  -- The interpolation at the zero.
  set w : ℝ := (s.re - 2⁻¹) / (2 - 2⁻¹) with hw_def
  have hw : 6 * δ ≤ w := by
    rw [hw_def, le_div_iff₀ (by norm_num)]
    linarith
  have hw1 : w ≤ 1 := by
    rw [hw_def, div_le_iff₀ (by norm_num)]
    linarith
  have hmem : s ∈ verticalClosedStrip 2⁻¹ 2 := ⟨by linarith, by linarith⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (2⁻¹ : ℝ) < 2) hmem hdiff hbdd hleft hright
  have hΨs : Ψ s = -(gaussianMellin j s ^ 2) := by
    simp [hΨ_def, hzero]
  rw [hΨs, norm_neg, norm_pow] at h3
  have hT0 : 0 ≤ T := hT.le
  have hexp : (C * T ^ (4 * δ)) ^ (1 - w) * (C * T ^ (-1 : ℝ)) ^ w =
      C * T ^ (4 * δ * (1 - w) + -1 * w) := by
    rw [Real.mul_rpow hCpos.le (by positivity), Real.mul_rpow hCpos.le (by positivity),
      ← Real.rpow_mul hT0, ← Real.rpow_mul hT0, Real.rpow_add hT, mul_mul_mul_comm,
      ← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one]
  rw [hexp] at h3
  refine h3.trans ?_
  have hexp_le : 4 * δ * (1 - w) + -1 * w ≤ -(2 * δ) := by nlinarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 hexp_le) hCpos.le

variable (j) in
/-- **Zero detection.** Let `δ > 0` and `H` be fixed. For all large `T`: if `χ ≠ 1` is primitive of
parity `j` and conductor `q ≤ T²` and `L(s, χ) = 0` for some `s` with `re s ≥ 1/2 + 9 δ` and
`|im s| ≤ H`, then `J(χ, T) > T ^ (2 δ)`. -/
theorem mass_lt_of_zero {δ : ℝ} (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ (j : ℕ) → (q : ℝ) ≤ T ^ 2 →
      1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ (2 * δ) < tailMass j (fun n : ℕ => χ n) T := by
  obtain ⟨C, hC⟩ := norm_sq_gaussianMellin_le_of_zero j
  obtain ⟨m, hm, hmK⟩ := exists_pos_le_norm_gaussianMellin (j := j)
    (K := Icc (2⁻¹ : ℝ) 1 ×ℂ Icc (-H) H) (isCompact_Icc.reProdIm isCompact_Icc)
    (fun s hs => lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1)
  have hlim : Tendsto (fun T : ℝ => C * T ^ (-(2 * δ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * δ)).const_mul C
  filter_upwards [hlim.eventually_lt_const (pow_pos hm 2), eventually_gt_atTop 0]
    with T hsmall hT q _ χ s hprim hχ hpar hq hre him hzero
  have hre1 : s.re ≤ 1 := by
    by_contra hlt
    exact χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (le_of_lt (not_le.1 hlt)) hzero
  by_contra hJ
  have hbound := hC hδ hprim hχ hpar hT hq (not_lt.1 hJ) hzero hre hre1
  have hsK : s ∈ Icc (2⁻¹ : ℝ) 1 ×ℂ Icc (-H) H :=
    mem_reProdIm.2 ⟨⟨by linarith, hre1⟩, abs_le.1 him⟩
  have hlow : m ^ 2 ≤ ‖gaussianMellin j s‖ ^ 2 := pow_le_pow_left₀ hm.le (hmK s hsK) 2
  linarith

end

end AegisOmega.TwistDensity
