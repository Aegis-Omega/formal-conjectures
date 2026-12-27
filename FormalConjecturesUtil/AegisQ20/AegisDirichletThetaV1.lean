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

module

public import Mathlib
public import FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1

@[expose] public section

/-!
# AEGIS Ω: theta series of Dirichlet characters (TWIST-02)

For `j = 0, 1` and coefficients `c : ℕ → ℂ`:

* `gaussianMonomial j z = z^j e^{-π z²}`;
* `gaussianTheta j c u = ∑_{n ≥ 1} c(n) (nu)^j e^{-π n² u²}`;
* `thetaSeries j c u = √u · gaussianTheta j c u`;
* `gaussianMellin j` is the Mellin transform of `gaussianMonomial j`; it equals
  `½ π^{-(s+j)/2} Γ((s+j)/2)` (`gaussianMellin_eq`).

Proved here, from Mathlib and `AegisPolyaVinogradovV1` (TWIST-01):

* bounds: `‖gaussianMonomial j t‖ ≤ 3 e^{-2t}`, `‖gaussianTheta j c t‖ ≤ 3 e^{-t}/t` and
  `‖thetaSeries j c t‖ ≤ 3 e^{-t}/√t` for `|c| ≤ 1`;
* measurability of `gaussianTheta j c` for arbitrary `c` (`measurable_gaussianTheta`);
* Mellin transforms: holomorphy and a bound on `1/2 ≤ Re z ≤ 2` for functions `O(e^{-t})`;
  `mellin (thetaSeries j c) (s - 1/2) = gaussianMellin j s · L(c, s)` for `Re s > 1`, and the
  Möbius form `gaussianMellin j s / L(χ, s)`;
* for a character `χ ≠ 1` mod `q`: `‖∑_{n ≤ N} χ(n)‖ ≤ q`, so by Abel summation
  `‖gaussianTheta j χ t‖ ≤ 3 q e · e^{-t}` (`norm_gaussianTheta_char_le`), and
  `mellin (gaussianTheta j χ) s = gaussianMellin j s · L(χ, s)` on `Re s > 0`
  (`mellin_gaussianTheta_char`, by the identity theorem from `Re s > 1`);
* for a primitive `χ` with `χ(-1) = (-1)^j`, the functional equation
  `2 θ(u) = (-i)^j / (q u) · τ(χ) · conj(2 θ(1/(q u)))` for `θ = gaussianTheta j χ`
  (`theta_functional_equation`). The sum over `n` splits into classes mod `q`; each class is a
  Hurwitz kernel of Mathlib (the `evenKernel` and `oddKernel` functional equations and the
  `cosKernel` and `sinKernel` series), and the sum against `χ` is TWIST-01's `transform_eq`. With
  `‖τ(χ)‖ = √q` it gives `‖thetaSeries j χ (1/(q u))‖ = ‖thetaSeries j χ u‖`, and the substitution
  `u ↦ 1/(q u)` gives `integral_norm_thetaSeries_div`.

AEGIS character work reused: the bijection `Fin q → ZMod q` of ZL-15 `sum_range_eq_univ`
(`evidence/zl01/AegisEvenObstructionV1.lean`) and the identity-theorem step of ZL-12a
(`evidence/zl01/AegisGqContinuationV1.lean`). Those are research files, so they are not imported.

The statements have the types and binders of the grh-lean lemmas of `DirichletTheta` that
`QuadraticTwist` uses, with these definitions in place of grh-lean's; the bodies of the definitions
are definitionally equal (`research/rh/aegis_math/alpoge_map/twist/`). No grh-lean code is used.
Evidence kind: `lean_kernel`.
-/

namespace AegisOmega.Twist

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-! ### Definitions -/

/-- `z ↦ z^j e^{-π z²}`. -/
def gaussianMonomial : Fin 2 → ℝ → ℝ :=
  fun (j : Fin 2) (z : ℝ) => z ^ (j : ℕ) * Real.exp (-Real.pi * z ^ 2)

/-- `u ↦ ∑_{n ≥ 1} c(n) (nu)^j e^{-π n² u²}`. -/
def gaussianTheta : Fin 2 → (ℕ → ℂ) → ℝ → ℂ :=
  fun (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) =>
    ∑' (n : ℕ+), c n * (gaussianMonomial j ((n : ℕ) * u) : ℂ)

/-- `u ↦ √u · gaussianTheta j c u`. -/
def thetaSeries : Fin 2 → (ℕ → ℂ) → ℝ → ℂ :=
  fun (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) => (√u : ℂ) * gaussianTheta j c u

/-- The Mellin transform of `gaussianMonomial j`. -/
def gaussianMellin : Fin 2 → ℂ → ℂ :=
  fun (j : Fin 2) => mellin fun (x : ℝ) => (gaussianMonomial j x : ℂ)

lemma gaussianMonomial_apply (j : Fin 2) (z : ℝ) :
    gaussianMonomial j z = z ^ (j : ℕ) * Real.exp (-Real.pi * z ^ 2) := rfl

lemma gaussianTheta_apply (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) :
    gaussianTheta j c u = ∑' (n : ℕ+), c n * (gaussianMonomial j ((n : ℕ) * u) : ℂ) := rfl

lemma thetaSeries_apply (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) :
    thetaSeries j c u = (√u : ℂ) * gaussianTheta j c u := rfl

lemma gaussianMellin_apply (j : Fin 2) (s : ℂ) :
    gaussianMellin j s = mellin (fun (x : ℝ) => (gaussianMonomial j x : ℂ)) s := rfl

lemma continuous_gaussianMonomial (j : Fin 2) : Continuous (gaussianMonomial j) := by
  show Continuous fun z : ℝ => z ^ (j : ℕ) * Real.exp (-Real.pi * z ^ 2)
  fun_prop

/-! ### Pointwise bounds -/

/-- `‖z^j e^{-π z²}‖ ≤ 3 e^{-2t}` for `t ≥ 0`. -/
lemma norm_gaussianMonomial_le {j : Fin 2} {t : ℝ} (ht : 0 ≤ t) :
    ‖gaussianMonomial j t‖ ≤ 3 * Real.exp (-t) ^ 2 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpow : t ^ (j : ℕ) ≤ 1 + t := by
    obtain h | h : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    · rw [h, pow_zero]; linarith
    · rw [h, pow_one]; linarith
  have hexp : 1 + t ≤ 3 * Real.exp (Real.pi * t ^ 2 - 2 * t) := by
    have h1 := Real.add_one_le_exp (Real.pi * t ^ 2 - 2 * t)
    have h2 : 3 * t ^ 2 ≤ Real.pi * t ^ 2 := mul_le_mul_of_nonneg_right hpi.le (sq_nonneg t)
    nlinarith [sq_nonneg (3 * t - 7 / 6)]
  have hE : Real.exp (-t) ^ 2 =
      Real.exp (-Real.pi * t ^ 2) * Real.exp (Real.pi * t ^ 2 - 2 * t) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hpos := Real.exp_pos (-Real.pi * t ^ 2)
  rw [gaussianMonomial_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg ht _) hpos.le), hE]
  calc t ^ (j : ℕ) * Real.exp (-Real.pi * t ^ 2)
      ≤ (3 * Real.exp (Real.pi * t ^ 2 - 2 * t)) * Real.exp (-Real.pi * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hpow.trans hexp) hpos.le
    _ = 3 * (Real.exp (-Real.pi * t ^ 2) * Real.exp (Real.pi * t ^ 2 - 2 * t)) := by ring

lemma norm_gaussianMonomial_abs (j : Fin 2) (z : ℝ) :
    ‖gaussianMonomial j z‖ = ‖gaussianMonomial j |z|‖ := by
  simp only [gaussianMonomial_apply, Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, sq_abs]

/-- For `|c| ≤ 1` and `t > 0` the series converges absolutely, and
`‖gaussianTheta j c t‖ ≤ 3 e^{-t} / t`. -/
lemma summable_and_norm_gaussianTheta_le {j : Fin 2} {c : ℕ → ℂ} {t : ℝ}
    (hc : ∀ (n : ℕ), ‖c n‖ ≤ 1) (ht : 0 < t) :
    (Summable fun (n : ℕ+) => c n * (gaussianMonomial j ((n : ℕ) * t) : ℂ)) ∧
      ‖gaussianTheta j c t‖ ≤ 3 * Real.exp (-t) / t := by
  have hx0 : 0 < Real.exp (-t) := Real.exp_pos _
  have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxt : Real.exp (-t) * (1 + t) ≤ 1 := by
    have h1 := Real.add_one_le_exp t
    have h2 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hr0 : 0 ≤ Real.exp (-t) ^ 2 := by positivity
  have hr1 : Real.exp (-t) ^ 2 < 1 := by nlinarith
  have hb : ∀ n : ℕ+, ‖c n * (gaussianMonomial j ((n : ℕ) * t) : ℂ)‖ ≤
      3 * (Real.exp (-t) ^ 2) ^ (n : ℕ) := by
    intro n
    rw [norm_mul, Complex.norm_real]
    have h2 := norm_gaussianMonomial_le (j := j) (t := (n : ℕ) * t) (by positivity)
    have h3 : Real.exp (-((n : ℕ) * t)) ^ 2 = (Real.exp (-t) ^ 2) ^ (n : ℕ) := by
      rw [show -((n : ℕ) * t) = (n : ℕ) * (-t) by ring, Real.exp_nat_mul, ← pow_mul, ← pow_mul,
        mul_comm]
    rw [h3] at h2
    calc ‖c n‖ * ‖gaussianMonomial j ((n : ℕ) * t)‖ ≤ 1 * (3 * (Real.exp (-t) ^ 2) ^ (n : ℕ)) :=
          mul_le_mul (hc n) h2 (norm_nonneg _) zero_le_one
      _ = 3 * (Real.exp (-t) ^ 2) ^ (n : ℕ) := one_mul _
  have hg : HasSum (fun n : ℕ+ => 3 * (Real.exp (-t) ^ 2) ^ (n : ℕ))
      (3 * Real.exp (-t) ^ 2 * (1 - Real.exp (-t) ^ 2)⁻¹) := by
    rw [hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ => 3 * (Real.exp (-t) ^ 2) ^ n)]
    have h2 : (fun n : ℕ => 3 * (Real.exp (-t) ^ 2) ^ (n + 1)) =
        fun n => 3 * Real.exp (-t) ^ 2 * (Real.exp (-t) ^ 2) ^ n := by
      funext n
      ring
    show HasSum (fun n : ℕ => 3 * (Real.exp (-t) ^ 2) ^ (n + 1)) _
    rw [h2]
    exact (hasSum_geometric_of_lt_one hr0 hr1).mul_left (3 * Real.exp (-t) ^ 2)
  refine ⟨Summable.of_norm_bounded hg.summable hb, ?_⟩
  rw [gaussianTheta_apply]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) ht]
  nlinarith [mul_nonneg hx0.le (sub_nonneg.2 hxt),
    mul_nonneg (sq_nonneg (Real.exp (-t))) (sub_nonneg.2 hx1.le)]

/-- `‖thetaSeries j c t‖ ≤ 3 e^{-t} / √t` for `|c| ≤ 1` and `t > 0`. -/
lemma norm_thetaSeries_le {j : Fin 2} {c : ℕ → ℂ} {t : ℝ}
    (hc : ∀ (n : ℕ), ‖c n‖ ≤ 1) (ht : 0 < t) :
    ‖thetaSeries j c t‖ ≤ 3 * Real.exp (-t) / √t := by
  have h := (summable_and_norm_gaussianTheta_le (j := j) hc ht).2
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  rw [thetaSeries_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc √t * ‖gaussianTheta j c t‖ ≤ √t * (3 * Real.exp (-t) / t) :=
        mul_le_mul_of_nonneg_left h hs.le
    _ = 3 * Real.exp (-t) / √t := by
        have h3 : 3 * Real.exp (-t) / √t = √t * (3 * Real.exp (-t)) / t := by
          rw [div_eq_div_iff hs.ne' ht.ne']
          linear_combination (-(3 * Real.exp (-t))) * hss
        rw [h3]
        ring

lemma norm_mul_moebius_le_one {c : ℕ → ℂ} (hc : ∀ (n : ℕ), ‖c n‖ ≤ 1) (n : ℕ) :
    ‖c n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_intCast]
  have h : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc ‖c n‖ * |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 * 1 :=
        mul_le_mul (hc n) h (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `t^(s - 1/2 - 1) θ(t) = t^(s - 1) · gaussianTheta(t)`. -/
lemma cpow_smul_thetaSeries {j : Fin 2} {c : ℕ → ℂ} {t : ℝ} (s : ℂ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j c t = (t : ℂ) ^ (s - 1) • gaussianTheta j c t := by
  rw [thetaSeries_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  have hsq : ((√t : ℝ) : ℂ) = (t : ℂ) ^ (2⁻¹ : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht.le]
    congr 1
    push_cast
    norm_num
  rw [hsq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 ht.ne')]
  congr 1
  ring

/-! ### Measurability -/

/-- `gaussianTheta j c` is measurable for every `c` (Mathlib's `Measurable.tsum`). -/
lemma measurable_gaussianTheta {j : Fin 2} {c : ℕ → ℂ} : Measurable (gaussianTheta j c) :=
  Measurable.tsum fun _ : ℕ+ => measurable_const.mul (Complex.continuous_ofReal.comp
    ((continuous_gaussianMonomial j).comp (continuous_const.mul continuous_id))).measurable

lemma measurable_thetaSeries {j : Fin 2} {c : ℕ → ℂ} : Measurable (thetaSeries j c) :=
  (Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.mul measurable_gaussianTheta

/-- `u ↦ ‖θ(u)‖ / u` is integrable on `(r, ∞)` for `r > 0`. -/
lemma integrableOn_norm_thetaSeries_div {j : Fin 2} {c : ℕ → ℂ} (hc : ∀ (n : ℕ), ‖c n‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun (u : ℝ) => ‖thetaSeries j c u‖ / u) (Set.Ioi r) volume := by
  have hg : IntegrableOn (fun u : ℝ => 3 / (√r * r) * Real.exp (-u)) (Set.Ioi r) :=
    (integrableOn_exp_neg_Ioi r).const_mul _
  refine Integrable.mono' hg (measurable_thetaSeries.norm.div measurable_id).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_))
  have hu0 : 0 < u := hr.trans hu
  have h1 := norm_thetaSeries_le (j := j) hc hu0
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) hu0.le)]
  have hsr : √r ≤ √u := Real.sqrt_le_sqrt hu.le
  have hsr0 : 0 < √r := Real.sqrt_pos.2 hr
  have hmono : √r * r ≤ √u * u := mul_le_mul hsr hu.le hr.le (Real.sqrt_nonneg _)
  calc ‖thetaSeries j c u‖ / u ≤ (3 * Real.exp (-u) / √u) / u :=
        div_le_div_of_nonneg_right h1 hu0.le
    _ = 3 * Real.exp (-u) / (√u * u) := by rw [div_div]
    _ ≤ 3 * Real.exp (-u) / (√r * r) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hmono
    _ = 3 / (√r * r) * Real.exp (-u) := by ring

/-! ### Mellin transforms -/

section ExpBound

variable {D : ℝ} {f : ℝ → ℂ}

lemma integrableOn_of_le_exp (hf : ∀ (t : ℝ), 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hm : Measurable f) : IntegrableOn f (Ioi 0) :=
  Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul D) hm.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => hf t ht))

lemma isBigO_atTop_of_le_exp (hf : ∀ (t : ℝ), 0 < t → ‖f t‖ ≤ D * Real.exp (-t)) :
    f =O[atTop] fun t => Real.exp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound D ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_one_mul]
  exact hf t ht

lemma isBigO_nhdsGT_of_le_exp (hf : ∀ (t : ℝ), 0 < t → ‖f t‖ ≤ D * Real.exp (-t)) :
    f =O[𝓝[>] 0] fun t : ℝ => t ^ (-(0 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound |D| ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
  calc ‖f t‖ ≤ D * Real.exp (-t) := hf t ht
    _ ≤ |D| * 1 := mul_le_mul (le_abs_self D)
        (Real.exp_le_one_iff.2 (by linarith [show (0:ℝ) < t from ht]))
        (Real.exp_pos _).le (abs_nonneg D)
    _ = |D| := mul_one _

lemma mellinConvergent_of_le_exp (hf : ∀ (t : ℝ), 0 < t → ‖f t‖ ≤ D * Real.exp (-t))
    (hm : Measurable f) {s : ℂ} (hs : 0 < s.re) : MellinConvergent f s :=
  mellinConvergent_of_isBigO_rpow_exp one_pos (integrableOn_of_le_exp hf hm).locallyIntegrableOn
    (isBigO_atTop_of_le_exp hf) (isBigO_nhdsGT_of_le_exp hf) hs

end ExpBound

/-- A measurable `f` with `‖f t‖ ≤ D e^{-t}` on `t > 0` has a Mellin transform holomorphic on
`Re z > 0` and bounded on `1/2 ≤ Re z ≤ 2`. -/
lemma mellin_differentiableOn_and_bounded {D : ℝ} {f : ℝ → ℂ}
    (hf : ∀ (t : ℝ), 0 < t → ‖f t‖ ≤ D * Real.exp (-t)) (hm : Measurable f) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
      ∃ (G : ℝ), ∀ (z : ℂ), z.re ∈ Set.Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  constructor
  · intro z hz
    exact (mellin_differentiableAt_of_isBigO_rpow_exp one_pos
      (integrableOn_of_le_exp hf hm).locallyIntegrableOn (isBigO_atTop_of_le_exp hf)
      (isBigO_nhdsGT_of_le_exp hf) hz).differentiableWithinAt
  · let g : ℝ → ℝ := fun t => (t ^ (-(1 / 2 : ℝ)) + t) * (D * Real.exp (-t))
    have hgint : IntegrableOn g (Ioi 0) := by
      have h1 := (Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 1 / 2)).const_mul D
      have h2 := (Real.GammaIntegral_convergent (by norm_num : (0:ℝ) < 2)).const_mul D
      refine IntegrableOn.congr_fun (h1.add h2) (fun t _ => ?_) measurableSet_Ioi
      simp only [g, Pi.add_apply]
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one]
      ring
    refine ⟨∫ t in Ioi (0:ℝ), g t, fun z hz => ?_⟩
    rw [mellin]
    refine norm_integral_le_of_norm_le hgint
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    have ht0 : (0:ℝ) < t := ht
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
    have hb : t ^ (z.re - 1) ≤ t ^ (-(1 / 2 : ℝ)) + t := by
      rcases le_total t 1 with h1 | h1
      · have := Real.rpow_le_rpow_of_exponent_ge ht0 h1 (by linarith [hz.1] : -(1 / 2 : ℝ) ≤ z.re - 1)
        linarith
      · have := Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hz.2] : z.re - 1 ≤ 1)
        rw [Real.rpow_one] at this
        have : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
        linarith
    exact mul_le_mul hb (hf t ht0) (norm_nonneg _)
      (add_nonneg (Real.rpow_nonneg ht0.le _) ht0.le)

lemma gaussianMellin_differentiableOn_and_bdd {j : Fin 2} :
    DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
      ∃ (G : ℝ), ∀ (z : ℂ), z.re ∈ Set.Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G :=
  mellin_differentiableOn_and_bounded (D := 3) (f := fun x => (gaussianMonomial j x : ℂ))
    (fun t ht => by
      rw [Complex.norm_real]
      have h := norm_gaussianMonomial_le (j := j) ht.le
      have h1 : Real.exp (-t) ^ 2 ≤ Real.exp (-t) := by
        have := Real.exp_le_one_iff.2 (by linarith : -t ≤ 0)
        nlinarith [Real.exp_pos (-t)]
      linarith)
    (Complex.continuous_ofReal.comp (continuous_gaussianMonomial j)).measurable

/-- `gaussianMellin j s = ½ π^{-(s+j)/2} Γ((s+j)/2)` for `Re s > 0`. -/
lemma gaussianMellin_eq {j : Fin 2} {s : ℂ} (hs : 0 < s.re) :
    gaussianMellin j s =
      2⁻¹ * ((Real.pi : ℂ) ^ (-((s + (j : ℕ)) / 2)) * Complex.Gamma ((s + (j : ℕ)) / 2)) := by
  have hj : (fun x : ℝ => (gaussianMonomial j x : ℂ)) =
      fun x : ℝ => (x : ℂ) ^ (((j : ℕ) : ℂ)) • ((Real.exp (-(Real.pi * x ^ (2:ℝ))) : ℝ) : ℂ) := by
    funext x
    rw [Complex.cpow_natCast, smul_eq_mul, gaussianMonomial_apply, Real.rpow_two]
    push_cast
    ring_nf
  rw [gaussianMellin_apply, hj, mellin_cpow_smul]
  have hw : 0 < ((s + ((j : ℕ) : ℂ)) / 2).re := by
    simp only [Complex.div_re, Complex.add_re, Complex.natCast_re]
    norm_num
    positivity
  rw [mellin_comp_rpow (fun y : ℝ => ((Real.exp (-(Real.pi * y)) : ℝ) : ℂ)),
    mellin_comp_mul_left (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) _ Real.pi_pos,
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by push_cast; exact hw)]
  rw [abs_two, Complex.real_smul, smul_eq_mul]
  push_cast
  ring_nf

lemma gaussianMellin_ne_zero {j : Fin 2} {s : ℂ} (hs : 0 < s.re) : gaussianMellin j s ≠ 0 := by
  rw [gaussianMellin_eq hs]
  have hw : 0 < ((s + ((j : ℕ) : ℂ)) / 2).re := by
    simp only [Complex.div_re, Complex.add_re, Complex.natCast_re]
    norm_num
    positivity
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hw))
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => hπ h.1

/-- On a compact set in `Re s > 0`, `‖gaussianMellin j s‖` is bounded below by a positive
constant. -/
lemma exists_pos_le_norm_gaussianMellin {j : Fin 2} {K : Set ℂ} (hK : IsCompact K)
    (hpos : ∀ s ∈ K, 0 < s.re) : ∃ c > 0, ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun s hs => hs.elim⟩
  have hcont : ContinuousOn (fun s => ‖gaussianMellin j s‖) K :=
    (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono fun s hs => hpos s hs).norm
  obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hne hcont
  exact ⟨‖gaussianMellin j s₀‖, norm_pos_iff.2 (gaussianMellin_ne_zero (hpos s₀ hs₀)),
    fun s hs => isMinOn_iff.1 hmin s hs⟩


/-! ### The Mellin transform for `Re s > 1` -/

lemma gaussianMellin_eq_Gammaℝ {j : Fin 2} {s : ℂ} (hs : 0 < s.re) :
    gaussianMellin j s = 2⁻¹ * Complex.Gammaℝ (s + (j : ℕ)) := by
  rw [gaussianMellin_eq hs, Complex.Gammaℝ_def, neg_div]

lemma tsum_pnat_div_cpow (c : ℕ → ℂ) (s : ℂ) :
    ∑' i : ℕ+, c i / ((i : ℕ) : ℂ) ^ s = LSeries c s := by
  rw [LSeries, ← tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero c s)]
  congr 1
  funext i
  rw [LSeries.term_of_ne_zero (PNat.ne_zero i)]

lemma summable_norm_div_rpow {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun i : ℕ+ => ‖c i‖ / |((i : ℕ) : ℝ)| ^ σ := by
  have h1 : Summable fun n : ℕ => 1 / (n : ℝ) ^ σ := Real.summable_one_div_nat_rpow.2 hσ
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (h1.comp_injective PNat.coe_injective)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (hc i) (by positivity)

lemma gaussianMonomial_mul_sqrt (j : Fin 2) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    gaussianMonomial j (x * √t) = (x * √t) ^ (j : ℕ) * Real.exp (-Real.pi * x ^ 2 * t) := by
  rw [gaussianMonomial_apply, mul_pow x (√t) 2, Real.sq_sqrt ht, ← mul_assoc]

lemma ofReal_abs_natCast (n : ℕ) : ((|(n : ℝ)| : ℝ) : ℂ) = (n : ℂ) := by
  rw [abs_of_nonneg (Nat.cast_nonneg n), Complex.ofReal_natCast]

lemma mellin_gaussianTheta_zero {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    mellin (gaussianTheta 0 c) s = gaussianMellin 0 s * LSeries c s := by
  have hs0 : 0 < s.re := by linarith
  let r : ℕ+ → ℝ := fun i => ((i : ℕ) : ℝ)
  have hr : ∀ i, r i ≠ 0 := fun i => Nat.cast_ne_zero.2 (PNat.ne_zero i)
  let F : ℝ → ℂ := fun t => ∑' i : ℕ+,
    if r i = 0 then 0 else c i * ((Real.exp (-Real.pi * r i ^ 2 * t) : ℝ) : ℂ)
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i : ℕ+ =>
      if r i = 0 then (0 : ℂ) else c i * ((Real.exp (-Real.pi * r i ^ 2 * t) : ℝ) : ℂ)) (F t) := by
    intro t ht
    refine Summable.hasSum ?_
    refine (summable_and_norm_gaussianTheta_le (j := 0) hc (Real.sqrt_pos.2 ht)).1.congr
      fun i => ?_
    rw [if_neg (hr i), gaussianMonomial_mul_sqrt 0 _ (le_of_lt ht)]
    simp [r]
  have hM := (hasSum_mellin_pi_mul_sq hs0 hF (summable_norm_div_rpow hc hs)).tsum_eq
  have hθ : gaussianTheta 0 c = fun u => F (u ^ (2 : ℝ)) := by
    funext u
    simp only [F, Real.rpow_two]
    rw [gaussianTheta_apply]
    congr 1
    funext i
    rw [if_neg (hr i), gaussianMonomial_apply]
    simp only [r, Fin.val_zero, pow_zero, one_mul, mul_pow, mul_assoc]
  have h2 : ∑' i : ℕ+, Complex.Gammaℝ s * c i / ((|r i| : ℝ) : ℂ) ^ s =
      Complex.Gammaℝ s * LSeries c s := by
    rw [← tsum_pnat_div_cpow, ← tsum_mul_left]
    congr 1
    funext i
    simp only [r, ofReal_abs_natCast, mul_div_assoc]
  rw [hθ, mellin_comp_rpow F s 2, show ((2 : ℝ) : ℂ) = 2 by norm_num, ← hM, h2,
    gaussianMellin_eq_Gammaℝ hs0, abs_two, Complex.real_smul]
  simp only [Fin.val_zero, Nat.cast_zero, add_zero]
  push_cast
  ring

lemma mellin_gaussianTheta_one {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    mellin (gaussianTheta 1 c) s = gaussianMellin 1 s * LSeries c s := by
  have hs0 : 0 < s.re := by linarith
  let r : ℕ+ → ℝ := fun i => ((i : ℕ) : ℝ)
  have hr : ∀ i, 0 < r i := fun i => Nat.cast_pos.2 (PNat.pos i)
  let F : ℝ → ℂ := fun t => ∑' i : ℕ+,
    c i * (r i : ℂ) * ((Real.exp (-Real.pi * r i ^ 2 * t) : ℝ) : ℂ)
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun i : ℕ+ =>
      c i * (r i : ℂ) * ((Real.exp (-Real.pi * r i ^ 2 * t) : ℝ) : ℂ)) (F t) := by
    intro t ht
    have ht' : 0 < √t := Real.sqrt_pos.2 ht
    have hne : ((√t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht'.ne'
    refine Summable.hasSum ?_
    refine (((summable_and_norm_gaussianTheta_le (j := 1) hc ht').1).mul_left
      ((√t : ℂ)⁻¹)).congr fun i => ?_
    rw [gaussianMonomial_mul_sqrt 1 _ (le_of_lt ht)]
    simp only [r, Fin.val_one, pow_one]
    push_cast
    field_simp
  have hM := (hasSum_mellin_pi_mul_sq' hs0 hF (summable_norm_div_rpow hc hs)).tsum_eq
  have hθ : gaussianTheta 1 c = fun u : ℝ => (u : ℂ) ^ (1 : ℂ) • F (u ^ (2 : ℝ)) := by
    funext u
    rw [Complex.cpow_one, smul_eq_mul, gaussianTheta_apply, Real.rpow_two]
    simp only [F]
    rw [← tsum_mul_left]
    congr 1
    funext i
    have he : Real.exp (-Real.pi * ((i : ℕ) * u) ^ 2) = Real.exp (-Real.pi * r i ^ 2 * u ^ 2) := by
      simp only [r]
      ring_nf
    rw [gaussianMonomial_apply, Fin.val_one, pow_one, he]
    simp only [r]
    push_cast
    ring
  have h2 : ∑' i : ℕ+, Complex.Gammaℝ (s + 1) * c i * (SignType.sign (r i) : ℂ) /
      ((|r i| : ℝ) : ℂ) ^ s = Complex.Gammaℝ (s + 1) * LSeries c s := by
    rw [← tsum_pnat_div_cpow, ← tsum_mul_left]
    congr 1
    funext i
    rw [sign_pos (hr i)]
    simp only [r, ofReal_abs_natCast, SignType.coe_one, mul_one, mul_div_assoc]
  rw [hθ, mellin_cpow_smul, mellin_comp_rpow F (s + 1) 2, show ((2 : ℝ) : ℂ) = 2 by norm_num,
    ← hM, h2, gaussianMellin_eq_Gammaℝ hs0, abs_two, Complex.real_smul]
  simp only [Fin.val_one, Nat.cast_one]
  push_cast
  ring

lemma mellin_gaussianTheta (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {s : ℂ}
    (hs : 1 < s.re) : mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  fin_cases j
  · exact mellin_gaussianTheta_zero hc hs
  · exact mellin_gaussianTheta_one hc hs

lemma mellin_thetaSeries_eq (j : Fin 2) (c : ℕ → ℂ) (s : ℂ) :
    mellin (thetaSeries j c) (s - 2⁻¹) = mellin (gaussianTheta j c) s := by
  rw [mellin, mellin]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht => cpow_smul_thetaSeries s ht

/-- `M[θ](s - 1/2) = M[g_j](s) · L(c, s)` for `|c| ≤ 1` and `Re s > 1`. -/
lemma mellin_thetaSeries {j : Fin 2} {c : ℕ → ℂ} {s : ℂ} (hc : ∀ (n : ℕ), ‖c n‖ ≤ 1)
    (hs : 1 < s.re) : mellin (thetaSeries j c) (s - 2⁻¹) = gaussianMellin j s * LSeries c s := by
  rw [mellin_thetaSeries_eq, mellin_gaussianTheta j hc hs]

/-- The Möbius-twisted theta series has Mellin transform `M[g_j](s) / L(χ, s)` for `Re s > 1`. -/
lemma mellin_thetaSeries_moebius {j : Fin 2} {q : ℕ} {s : ℂ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    mellin (thetaSeries j fun (n : ℕ) => χ n * (ArithmeticFunction.moebius n : ℂ)) (s - 2⁻¹) =
      gaussianMellin j s / DirichletCharacter.LFunction χ s := by
  rw [mellin_thetaSeries (c := fun n => χ n * (ArithmeticFunction.moebius n : ℂ))
    (norm_mul_moebius_le_one fun n => χ.norm_le_one n) hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at h
  have h2 : LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s =
      (DirichletCharacter.LFunction χ s)⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [h2, div_eq_mul_inv]

/-! ### Dirichlet characters: the bound and the continuation -/

/-- The derivative of `gaussianMonomial j`. -/
def gaussianMonomialDeriv (j : Fin 2) (y : ℝ) : ℝ :=
  ((j : ℕ) * y ^ ((j : ℕ) - 1) - 2 * Real.pi * y ^ ((j : ℕ) + 1)) * Real.exp (-Real.pi * y ^ 2)

lemma hasDerivAt_gaussianMonomial (j : Fin 2) (y : ℝ) :
    HasDerivAt (gaussianMonomial j) (gaussianMonomialDeriv j y) y := by
  have h1 : HasDerivAt (fun z : ℝ => z ^ (j : ℕ)) ((j : ℕ) * y ^ ((j : ℕ) - 1)) y :=
    hasDerivAt_pow (j : ℕ) y
  have h2 := ((hasDerivAt_pow 2 y).const_mul (-Real.pi)).exp
  have hfun : gaussianMonomial j =
      (fun z : ℝ => z ^ (j : ℕ)) * fun x => Real.exp (-Real.pi * x ^ 2) := by
    funext z
    rfl
  rw [hfun]
  refine (h1.mul h2).congr_deriv ?_
  simp only [gaussianMonomialDeriv]
  norm_num
  ring

lemma abs_gaussianMonomialDeriv_le {j : Fin 2} {y : ℝ} (hy : 0 ≤ y) :
    |gaussianMonomialDeriv j y| ≤ 3 * Real.exp (-y) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hE : Real.exp (-y) = Real.exp (-Real.pi * y ^ 2) * Real.exp (Real.pi * y ^ 2 - y) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp := Real.add_one_le_exp (Real.pi * y ^ 2 - y)
  have hpos := Real.exp_pos (-Real.pi * y ^ 2)
  have hpoly : |((j : ℕ) * y ^ ((j : ℕ) - 1) - 2 * Real.pi * y ^ ((j : ℕ) + 1) : ℝ)| ≤
      3 * Real.exp (Real.pi * y ^ 2 - y) := by
    obtain h | h : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    · have h0 : ((0 : ℕ) : ℝ) * y ^ (0 - 1) - 2 * Real.pi * y ^ (0 + 1) = -(2 * Real.pi * y) := by
        simp
      rw [h, h0, abs_neg, abs_of_nonneg (by positivity)]
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (y - 1 / 2)),
        mul_nonneg (sub_nonneg.2 hpi3.le) hy]
    · rw [h]
      norm_num
      rw [abs_le]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.2 hpi3.le) (sq_nonneg y), sq_nonneg (y - 1 / 2)]
      · nlinarith [mul_nonneg (sub_nonneg.2 hpi3.le) (sq_nonneg y), sq_nonneg (y - 1 / 10)]
  rw [gaussianMonomialDeriv, abs_mul, abs_of_pos (Real.exp_pos _), hE]
  calc _ ≤ 3 * Real.exp (Real.pi * y ^ 2 - y) * Real.exp (-Real.pi * y ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly hpos.le
    _ = _ := by ring

lemma abs_gaussianMonomial_le_one (j : Fin 2) {y : ℝ} (hy : 0 ≤ y) :
    |gaussianMonomial j y| ≤ 1 := by
  rw [gaussianMonomial_apply, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg hy _)]
  have h1 := Real.add_one_le_exp (Real.pi * y ^ 2)
  have h2 : Real.exp (Real.pi * y ^ 2) * Real.exp (-Real.pi * y ^ 2) = 1 := by
    rw [← Real.exp_add]
    simp
  have hpow : y ^ (j : ℕ) ≤ Real.pi * y ^ 2 + 1 := by
    obtain h | h : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
    · rw [h, pow_zero]
      nlinarith [Real.pi_pos, sq_nonneg y]
    · rw [h, pow_one]
      nlinarith [Real.pi_gt_three, sq_nonneg (y - 1 / 2), sq_nonneg y]
  calc y ^ (j : ℕ) * Real.exp (-Real.pi * y ^ 2)
      ≤ Real.exp (Real.pi * y ^ 2) * Real.exp (-Real.pi * y ^ 2) :=
        mul_le_mul_of_nonneg_right (hpow.trans h1) (Real.exp_pos _).le
    _ = 1 := h2

section Character

variable {q : ℕ} [NeZero q]

/-- A full period of a nontrivial character sums to `0`, from any starting point. The bijection
`Fin q → ZMod q` is the one of ZL-15 `sum_range_eq_univ`. -/
lemma sum_range_shift_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
  have hbij : Function.Bijective (fun i : Fin q => ((i : ℕ) : ZMod q)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => Fin.ext ?_, by simp⟩
    have := (ZMod.natCast_eq_natCast_iff' i j q).1 h
    rwa [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at this
  rw [← Fin.sum_univ_eq_sum_range (fun k => χ ((m + k : ℕ) : ZMod q))]
  calc ∑ i : Fin q, χ ((m + i : ℕ) : ZMod q) = ∑ a : ZMod q, χ ((m : ZMod q) + a) :=
        Fintype.sum_bijective _ hbij _ _ fun i => by push_cast; rfl
    _ = ∑ a : ZMod q, χ a := Fintype.sum_equiv (Equiv.addLeft (m : ZMod q)) _ _ fun _ => rfl
    _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

lemma norm_sum_range_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.range n, χ k‖ ≤ q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n q with h | h
    · calc ‖∑ k ∈ Finset.range n, χ k‖ ≤ ∑ k ∈ Finset.range n, ‖χ k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
        _ = n := by simp
        _ ≤ q := by exact_mod_cast h.le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [add_comm q m, Finset.sum_range_add, sum_range_shift_eq_zero hχ, add_zero]
      exact ih m (by have := NeZero.pos q; omega)

lemma norm_sum_Icc_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 0 n, χ k‖ ≤ q := by
  have h := norm_sum_range_le hχ (n + 1)
  rwa [Nat.range_succ_eq_Icc_zero] at h

lemma ne_one_of_ne_one {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : q ≠ 1 := by
  rintro rfl
  exact hχ (DirichletCharacter.level_one χ)

lemma apply_zero_of_ne_one {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : χ 0 = 0 := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 (ne_one_of_ne_one hχ)
  exact χ.map_zero

omit [NeZero q] in
/-- The theta series of `χ`, indexed from `1`. -/
lemma hasSum_succ_char {j : Fin 2} {χ : DirichletCharacter ℂ q} {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => χ ((n + 1 : ℕ) : ZMod q) * (gaussianMonomial j ((n + 1 : ℕ) * t) : ℂ))
      (gaussianTheta j (fun n => χ n) t) :=
  (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ => χ n * (gaussianMonomial j (n * t) : ℂ))).1
    (summable_and_norm_gaussianTheta_le (j := j) (fun n => χ.norm_le_one n) ht).1.hasSum

/-- The theta series of a nontrivial `χ` as a sum over `ℕ` (the term at `0` vanishes). -/
lemma hasSum_nat_char {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {t : ℝ}
    (ht : 0 < t) :
    HasSum (fun n : ℕ => χ n * (gaussianMonomial j (n * t) : ℂ))
      (gaussianTheta j (fun n => χ n) t) := by
  have h := (hasSum_nat_add_iff (f := fun n : ℕ => χ n * (gaussianMonomial j (n * t) : ℂ)) 1).1
    (hasSum_succ_char ht)
  simpa [apply_zero_of_ne_one hχ] using h

/-- Abel summation: `‖∑ χ(n) g_j(n t)‖ ≤ 4q` for a nontrivial character. -/
lemma norm_gaussianTheta_char_le_four {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {t : ℝ} (ht : 0 < t) : ‖gaussianTheta j (fun n => χ n) t‖ ≤ 4 * q := by
  have hχ0 := apply_zero_of_ne_one hχ
  set f : ℝ → ℂ := fun x => (gaussianMonomial j (x * t) : ℂ) with hf
  have hderiv : ∀ x, HasDerivAt f ((gaussianMonomialDeriv j (x * t) * t : ℝ) : ℂ) x := by
    intro x
    rw [hf]
    exact ((hasDerivAt_gaussianMonomial j (x * t)).comp x (hasDerivAt_mul_const t)).ofReal_comp
  have hderiv_eq : deriv f = fun x => ((gaussianMonomialDeriv j (x * t) * t : ℝ) : ℂ) :=
    funext fun x => (hderiv x).deriv
  have hcont : Continuous fun x => ((gaussianMonomialDeriv j (x * t) * t : ℝ) : ℂ) := by
    unfold gaussianMonomialDeriv
    fun_prop
  have hAbel : ∀ N : ℕ, ‖∑ k ∈ Finset.Ioc 0 N, f k * χ k‖ ≤ 4 * q := by
    intro N
    have h := sum_mul_eq_sub_sub_integral_mul (fun n => χ n) (f := f) (a := 0) (b := N) le_rfl
      (Nat.cast_nonneg N) (fun x _ => (hderiv x).differentiableAt)
      (by rw [hderiv_eq]; exact hcont.integrableOn_Icc)
    rw [Nat.floor_zero, Nat.floor_natCast] at h
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero, hχ0, mul_zero,
      sub_zero] at h
    rw [h]
    have hfN : ‖f N‖ ≤ 1 := by
      simp only [hf, Complex.norm_real, Real.norm_eq_abs]
      exact abs_gaussianMonomial_le_one j (by positivity)
    have hA := norm_sum_Icc_le hχ N
    have hb : ∀ x ∈ Ioc (0:ℝ) N, ‖deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, χ k‖ ≤
        q * (3 * t * Real.exp (-t * x)) := by
      intro x hx
      rw [norm_mul, hderiv_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ht]
      have h1 := abs_gaussianMonomialDeriv_le (j := j) (mul_nonneg hx.1.le ht.le)
      have h2 := norm_sum_Icc_le hχ ⌊x⌋₊
      rw [show -(x * t) = -t * x by ring] at h1
      calc |gaussianMonomialDeriv j (x * t)| * t * ‖∑ k ∈ Finset.Icc 0 ⌊x⌋₊, χ k‖
          ≤ (3 * Real.exp (-t * x)) * t * q := by gcongr
        _ = q * (3 * t * Real.exp (-t * x)) := by ring
    have hint : IntegrableOn (fun x : ℝ => (q : ℝ) * (3 * t * Real.exp (-t * x))) (Ioi 0) :=
      ((exp_neg_integrableOn_Ioi 0 ht).const_mul (3 * t)).const_mul (q : ℝ)
    have hI : ‖∫ x in Ioc (0:ℝ) N, deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, χ k‖ ≤ 3 * q := by
      calc _ ≤ ∫ x in Ioc (0:ℝ) N, (q : ℝ) * (3 * t * Real.exp (-t * x)) :=
            norm_integral_le_of_norm_le (hint.mono_set Ioc_subset_Ioi_self)
              ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb))
        _ ≤ ∫ x in Ioi (0:ℝ), (q : ℝ) * (3 * t * Real.exp (-t * x)) :=
            setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2
              (Eventually.of_forall fun x _ => by positivity)) Ioc_subset_Ioi_self.eventuallyLE
        _ = 3 * q := by
            rw [integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ht),
              mul_zero, Real.exp_zero]
            field_simp
    calc _ ≤ ‖f N * ∑ k ∈ Finset.Icc 0 N, χ k‖ +
          ‖∫ x in Ioc (0:ℝ) N, deriv f x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, χ k‖ := norm_sub_le _ _
      _ ≤ 1 * q + 3 * q := by
          rw [norm_mul]
          gcongr
      _ = 4 * q := by ring
  set g : ℕ → ℂ := fun n => χ n * (gaussianMonomial j (n * t) : ℂ) with hg
  have hg0 : g 0 = 0 := by simp [hg, hχ0]
  have hHas : HasSum g (gaussianTheta j (fun n => χ n) t) := hasSum_nat_char hχ ht
  have hT := (hHas.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine le_of_tendsto' hT.norm fun N => ?_
  show ‖∑ i ∈ Finset.range (N + 1), g i‖ ≤ 4 * q
  have : ∑ i ∈ Finset.range (N + 1), g i = ∑ k ∈ Finset.Ioc 0 N, f k * χ k := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le N), hg0,
      add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hg, hf, mul_comm]
  rw [this]
  exact hAbel N

/-- `‖∑ χ(n) g_j(n t)‖ ≤ 3 q e · e^{-t}` for a nontrivial character. -/
lemma norm_gaussianTheta_char_le' {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {t : ℝ} (ht : 0 < t) :
    ‖gaussianTheta j (fun n => χ n) t‖ ≤ 3 * q * Real.exp 1 * Real.exp (-t) := by
  have hq2 : (2 : ℝ) ≤ q := by
    have h1 := ne_one_of_ne_one hχ
    have h0 := NeZero.ne q
    exact_mod_cast (show 2 ≤ q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  rcases le_or_gt (1 / q : ℝ) t with h | h
  · have h1 := (summable_and_norm_gaussianTheta_le (j := j) (fun n => χ.norm_le_one n) ht).2
    have hqt : 1 ≤ t * q := (div_le_iff₀ hq0).1 h
    have h2 : 3 * Real.exp (-t) / t ≤ 3 * q * Real.exp (-t) := by
      rw [div_le_iff₀ ht]
      nlinarith [mul_nonneg (Real.exp_pos (-t)).le (sub_nonneg.2 hqt)]
    have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h3 : 3 * q * Real.exp (-t) ≤ 3 * q * Real.exp 1 * Real.exp (-t) := by
      nlinarith [mul_nonneg (mul_nonneg hq0.le (Real.exp_pos (-t)).le) (sub_nonneg.2 he)]
    linarith
  · have h1 := norm_gaussianTheta_char_le_four (j := j) hχ ht
    have h2 : 2 - t ≤ Real.exp (1 - t) := by linarith [Real.add_one_le_exp (1 - t)]
    have h3 : t ≤ 1 / 2 := by
      calc t ≤ 1 / q := h.le
        _ ≤ 1 / 2 := by gcongr
    have he : Real.exp 1 * Real.exp (-t) = Real.exp (1 - t) := by
      rw [← Real.exp_add]
      ring_nf
    rw [mul_assoc (3 * (q : ℝ)), he]
    calc _ ≤ 4 * (q : ℝ) := h1
      _ ≤ 3 * q * (3 / 2) := by linarith
      _ ≤ 3 * q * Real.exp (1 - t) := by gcongr; linarith

/-- For a nontrivial character the Mellin transform of `∑ χ(n) g_j(n t)` is
`M[g_j](s) L(χ, s)` on `Re s > 0`: both sides are holomorphic there and agree for `Re s > 1`
(the identity-theorem step of ZL-12a). -/
lemma mellin_gaussianTheta_char' {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n => χ n) s =
      gaussianMellin j s * DirichletCharacter.LFunction χ s := by
  have hUo : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (mellin (gaussianTheta j fun n => χ n)) {z : ℂ | 0 < z.re} :=
    ((mellin_differentiableOn_and_bounded (D := 3 * q * Real.exp 1)
      (fun t ht => norm_gaussianTheta_char_le' hχ ht) measurable_gaussianTheta).1).analyticOnNhd
      hUo
  have hg : AnalyticOnNhd ℂ (fun z => gaussianMellin j z * DirichletCharacter.LFunction χ z)
      {z : ℂ | 0 < z.re} :=
    (gaussianMellin_differentiableOn_and_bdd.1.mul
      (DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : mellin (gaussianTheta j fun n => χ n) =ᶠ[𝓝 2]
      fun z => gaussianMellin j z * DirichletCharacter.LFunction χ z := by
    have hV : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hV] with z hz
    rw [mellin_gaussianTheta j (fun n => χ.norm_le_one n) hz,
      DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_halfSpace_re_gt (r := 0)).isPreconnected
    h2 hev hs


/-! ### The theta functional equation for a primitive character -/

lemma gaussianMonomial_neg (j : Fin 2) (y : ℝ) :
    gaussianMonomial j (-y) = (-1) ^ (j : ℕ) * gaussianMonomial j y := by
  rw [gaussianMonomial_apply, gaussianMonomial_apply, neg_pow, neg_sq]
  ring

lemma gaussianMonomial_mul (j : Fin 2) (x y : ℝ) :
    gaussianMonomial j (x * y) = (x * y) ^ (j : ℕ) * Real.exp (-Real.pi * x ^ 2 * y ^ 2) := by
  rw [gaussianMonomial_apply, mul_pow x y 2, ← mul_assoc]

/-- With `χ(-1) = (-1)^j`, the sum over `ℤ` is twice the theta series. -/
lemma hasSum_int_char {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hpar : χ (-1) = (-1) ^ (j : ℕ)) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℤ => χ n * (gaussianMonomial j (n * u) : ℂ))
      (2 * gaussianTheta j (fun n => χ n) u) := by
  rw [two_mul]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa using hasSum_nat_char (j := j) hχ hu
  · have hsq : χ (-1) * (-1) ^ (j : ℕ) = 1 := by
      rw [hpar, ← mul_pow]
      norm_num
    convert hasSum_succ_char (j := j) (χ := χ) hu using 1
    funext n
    push_cast
    rw [neg_mul, gaussianMonomial_neg, neg_eq_neg_one_mul ((n : ZMod q) + 1), map_mul]
    push_cast
    linear_combination (χ ((n : ZMod q) + 1) * (gaussianMonomial j ((n + 1) * u) : ℂ)) * hsq

/-- A sum over the residue class `a` mod `q`, written over `ℤ`. -/
lemma hasSum_ite_residue {f : ℤ → ℂ} {A : ℂ} (a : ZMod q)
    (h : HasSum (fun m : ℤ => f (q * m + a.val)) A) :
    HasSum (fun n : ℤ => if (n : ZMod q) = a then f n else 0) A := by
  have hq : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (NeZero.ne q)
  have hinj : Function.Injective (fun m : ℤ => (q : ℤ) * m + a.val) := by
    intro m₁ m₂ h12
    have h' : (q : ℤ) * m₁ = q * m₂ := by simpa using h12
    exact mul_left_cancel₀ hq h'
  refine (hinj.hasSum_iff fun n hn => ?_).1 ?_
  · rw [if_neg]
    intro hna
    apply hn
    have hdvd : (q : ℤ) ∣ n - a.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hna, ZMod.natCast_zmod_val, sub_self]
    refine ⟨(n - a.val) / q, ?_⟩
    simp only
    rw [Int.mul_ediv_cancel' hdvd]
    ring
  · convert h using 1
    funext m
    simp only [Function.comp_apply]
    rw [if_pos]
    push_cast
    simp

lemma sq_rpow_half {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx]

lemma sq_rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (3 / 2 : ℝ) = x ^ 3 := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]
  norm_num

lemma aux_I_term (A B n v : ℂ) : A * (n * v * B) = I * v * (-I * n * A * B) := by
  linear_combination (n * v * A * B) * Complex.I_sq

lemma aux_I_value {w K : ℂ} (hw : w ≠ 0) : (-I) / w * (I * (1 / w) * K) = w * (1 / w ^ 3 * K) := by
  have h1 : (-I) / w * (I * (1 / w) * K) = (-I * I) * K / w ^ 2 := by ring
  rw [h1, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  field_simp

/-- One residue class `r` of the theta sum at `u`, through the Hurwitz kernels' functional
equations: it is `(-i)^j/(qu)` times the `r`-twisted theta sum at `1/(qu)`. -/
lemma hasSum_residue_fourier (j : Fin 2) (r : ℕ) {u : ℝ} (hu : 0 < u) :
    ∃ W : ℂ, HasSum (fun n : ℤ => cexp (2 * Real.pi * I * (((r : ℝ) / q : ℝ) : ℂ) * n) *
        (gaussianMonomial j (n * (1 / (q * u))) : ℂ)) W ∧
      HasSum (fun m : ℤ => (gaussianMonomial j (((q * m + r : ℤ) : ℝ) * u) : ℂ))
        ((-I) ^ (j : ℕ) / (q * u) * W) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hqu : 0 < (q : ℝ) * u := mul_pos hq hu
  have hv : 0 < 1 / ((q : ℝ) * u) := by positivity
  have hx : 0 < ((q : ℝ) * u) ^ 2 := by positivity
  have hv2 : 1 / ((q : ℝ) * u) ^ 2 = (1 / ((q : ℝ) * u)) ^ 2 := by rw [one_div_pow]
  have hres : ∀ m : ℤ, ((q * m + r : ℤ) : ℝ) * u = (m + (r : ℝ) / q) * ((q : ℝ) * u) := by
    intro m
    push_cast
    field_simp
  have hw : ((q : ℂ) * u) ≠ 0 := by
    have : ((q : ℝ) * u : ℝ) ≠ 0 := hqu.ne'
    exact_mod_cast this
  fin_cases j
  · have hcos := HurwitzZeta.hasSum_int_cosKernel ((r : ℝ) / q) (pow_pos hv 2)
    refine ⟨(HurwitzZeta.cosKernel (((r : ℝ) / q : ℝ) : UnitAddCircle)
      ((1 / ((q : ℝ) * u)) ^ 2) : ℂ), ?_, ?_⟩
    · convert hcos using 1
      funext n
      rw [gaussianMonomial_mul]
      simp
    · have h := HurwitzZeta.hasSum_int_evenKernel ((r : ℝ) / q) hx
      rw [HurwitzZeta.evenKernel_functional_equation, sq_rpow_half hqu.le, hv2] at h
      convert Complex.hasSum_ofReal.2 h using 1
      · funext m
        rw [hres m, gaussianMonomial_mul]
        simp
      · simp
  · have hsin := HurwitzZeta.hasSum_int_sinKernel ((r : ℝ) / q) (pow_pos hv 2)
    set K : ℝ := HurwitzZeta.sinKernel (((r : ℝ) / q : ℝ) : UnitAddCircle)
      ((1 / ((q : ℝ) * u)) ^ 2) with hK
    refine ⟨I * ((1 / ((q : ℝ) * u) : ℝ) : ℂ) * (K : ℂ), ?_, ?_⟩
    · refine (hsin.mul_left (I * ((1 / ((q : ℝ) * u) : ℝ) : ℂ))).congr_fun fun n => ?_
      rw [gaussianMonomial_mul]
      simp only [pow_one, Complex.ofReal_mul, Complex.ofReal_intCast]
      exact aux_I_term _ _ _ _
    · have h := HurwitzZeta.hasSum_int_oddKernel ((r : ℝ) / q) hx
      rw [HurwitzZeta.oddKernel_functional_equation, sq_rpow_three_halves hqu.le, hv2] at h
      have hval : (-I) ^ (1 : ℕ) / ((q : ℂ) * u) * (I * ((1 / ((q : ℝ) * u) : ℝ) : ℂ) * (K : ℂ)) =
          (q : ℂ) * u * ((1 / ((q : ℝ) * u) ^ 3 * K : ℝ) : ℂ) := by
        rw [pow_one]
        push_cast
        exact aux_I_value hw
      simp only
      rw [hval]
      refine ((Complex.hasSum_ofReal.2 h).mul_left ((q : ℂ) * u)).congr_fun fun m => ?_
      rw [hres m, gaussianMonomial_mul]
      simp only [pow_one]
      push_cast
      ring


lemma cexp_eq_stdAddChar (a : ZMod q) (n : ℤ) :
    cexp (2 * Real.pi * I * (((a.val : ℝ) / q : ℝ) : ℂ) * n) =
      ZMod.stdAddChar ((n : ZMod q) * a) := by
  have h : ((n : ZMod q) * a) = ((n * a.val : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h, ZMod.stdAddChar_apply, ZMod.toCircle_intCast]
  congr 1
  push_cast
  ring

/-- The theta functional equation for a primitive character `χ` mod `q` with
`χ(-1) = (-1)^j`, where `θ*(u) = ∑_{n ≥ 1} χ(n) g_j(n u)`:
`2 θ*(u) = (-i)^j τ(χ)/(q u) · conj(2 θ*(1/(q u)))`. -/
lemma theta_functional_equation {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hpar : χ (-1) = (-1) ^ (j : ℕ)) (hprim : χ.IsPrimitive) {u : ℝ} (hu : 0 < u) :
    2 * gaussianTheta j (fun n => χ n) u = (-I) ^ (j : ℕ) / (q * u) *
      (gaussSum χ ZMod.stdAddChar * star (2 * gaussianTheta j (fun n => χ n) (1 / (q * u)))) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hv : 0 < 1 / ((q : ℝ) * u) := by positivity
  choose W hW1 hW2 using fun a : ZMod q => hasSum_residue_fourier (q := q) j a.val hu
  have hL : HasSum (fun n : ℤ => χ n * (gaussianMonomial j (n * u) : ℂ))
      (∑ a : ZMod q, χ a * ((-I) ^ (j : ℕ) / (q * u) * W a)) := by
    have h := hasSum_sum (s := Finset.univ) fun a _ => hasSum_ite_residue
      (f := fun n : ℤ => χ a * (gaussianMonomial j (n * u) : ℂ)) a ((hW2 a).mul_left (χ a))
    refine h.congr_fun fun n => ?_
    rw [Finset.sum_ite_eq]
    simp
  have hR : HasSum (fun n : ℤ => gaussSum χ ZMod.stdAddChar *
      (χ⁻¹ n * (gaussianMonomial j (n * (1 / (q * u))) : ℂ))) (∑ a : ZMod q, χ a * W a) := by
    have h := hasSum_sum (s := Finset.univ) fun a _ => (hW1 a).mul_left (χ a)
    refine h.congr_fun fun n => ?_
    have h1 : ∀ a : ZMod q, χ a * (cexp (2 * Real.pi * I * (((a.val : ℝ) / q : ℝ) : ℂ) * n) *
        (gaussianMonomial j (n * (1 / (q * u))) : ℂ)) =
        χ a * ZMod.stdAddChar ((n : ZMod q) * a) * (gaussianMonomial j (n * (1 / (q * u))) : ℂ) := by
      intro a
      rw [cexp_eq_stdAddChar]
      ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_mul, transform_eq hprim]
    ring
  have hS : HasSum (fun n : ℤ => gaussSum χ ZMod.stdAddChar *
      (χ⁻¹ n * (gaussianMonomial j (n * (1 / (q * u))) : ℂ)))
      (gaussSum χ ZMod.stdAddChar * star (2 * gaussianTheta j (fun n => χ n) (1 / (q * u)))) := by
    refine ((hasSum_int_char hχ hpar hv).star.mul_left _).congr_fun fun n => ?_
    rw [star_mul', MulChar.star_apply', Complex.star_def, Complex.conj_ofReal]
  have e1 := (hasSum_int_char hχ hpar hu).unique hL
  have e2 := hR.unique hS
  rw [e1, ← e2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `‖θ(1/(q u))‖ = ‖θ(u)‖` for a primitive character with `χ(-1) = (-1)^j`. -/
lemma norm_thetaSeries_inv {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hpar : χ (-1) = (-1) ^ (j : ℕ)) (hprim : χ.IsPrimitive) {u : ℝ} (hu : 0 < u) :
    ‖thetaSeries j (fun n => χ n) (1 / (q * u))‖ = ‖thetaSeries j (fun n => χ n) u‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hqu : 0 < (q : ℝ) * u := mul_pos hq hu
  have h := congrArg (‖·‖) (theta_functional_equation hχ hpar hprim hu)
  simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_I, one_pow, norm_star,
    norm_gaussSum_of_isPrimitive hprim, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hu, Complex.norm_two] at h
  simp only [thetaSeries_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq.le
  have hsu : √u * √u = u := Real.mul_self_sqrt hu.le
  have hsv : √(1 / ((q : ℝ) * u)) = 1 / (√(q : ℝ) * √u) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hq.le]
  have hsq0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq
  have hsu0 : 0 < √u := Real.sqrt_pos.2 hu
  rw [hsv]
  set A := ‖gaussianTheta j (fun n => χ n) u‖
  set B := ‖gaussianTheta j (fun n => χ n) (1 / (q * u))‖
  have hA : A = √(q : ℝ) * B / ((q : ℝ) * u) := by
    field_simp at h
    field_simp
    linarith
  rw [hA]
  field_simp
  rw [Real.sq_sqrt hq.le, Real.sq_sqrt hu.le]
  ring

/-- `∫_0^∞ ‖θ(u)‖ du/u = 2 ∫_{1/√q}^∞ ‖θ(u)‖ du/u`: the substitution `u ↦ 1/(q u)` maps
`(1/√q, ∞)` onto `(0, 1/√q)` and preserves `‖θ‖ du/u`. -/
lemma integral_norm_thetaSeries_div' {j : Fin 2} {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hpar : χ (-1) = (-1) ^ (j : ℕ)) (hprim : χ.IsPrimitive) :
    ∫ (u : ℝ) in Set.Ioi 0, ‖thetaSeries j (fun n => χ n) u‖ / u =
      2 * ∫ (u : ℝ) in Set.Ioi (√q)⁻¹, ‖thetaSeries j (fun n => χ n) u‖ / u := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hsq0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq
  have ha0 : 0 < (√(q : ℝ))⁻¹ := inv_pos.2 hsq0
  have hqa : (q : ℝ) * (√(q : ℝ))⁻¹ = √q := by
    rw [mul_inv_eq_iff_eq_mul₀ hsq0.ne', Real.mul_self_sqrt hq.le]
  have hφd : ∀ v ∈ Ioi (√(q : ℝ))⁻¹, HasDerivWithinAt (fun v : ℝ => (q : ℝ)⁻¹ * v⁻¹)
      ((q : ℝ)⁻¹ * (-(v ^ 2)⁻¹)) (Ioi (√(q : ℝ))⁻¹) v := fun v hv =>
    ((hasDerivAt_inv (ha0.trans hv).ne').const_mul _).hasDerivWithinAt
  have hφi : InjOn (fun v : ℝ => (q : ℝ)⁻¹ * v⁻¹) (Ioi (√(q : ℝ))⁻¹) := by
    intro v₁ _ v₂ _ h12
    exact inv_inj.1 (mul_left_cancel₀ (inv_ne_zero hq.ne') h12)
  have himg : (fun v : ℝ => (q : ℝ)⁻¹ * v⁻¹) '' Ioi (√(q : ℝ))⁻¹ = Ioo 0 (√(q : ℝ))⁻¹ := by
    ext x
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv0 : 0 < v := ha0.trans hv
      refine ⟨by positivity, ?_⟩
      have h1 : √(q : ℝ) < q * v := by
        rw [← hqa]
        exact mul_lt_mul_of_pos_left hv hq
      have h2 := one_div_lt_one_div_of_lt hsq0 h1
      rw [one_div, one_div, mul_inv] at h2
      exact h2
    · rintro ⟨hx0, hxa⟩
      refine ⟨(q : ℝ)⁻¹ * x⁻¹, ?_, ?_⟩
      · have h1 : (q : ℝ) * x < √q := by
          rw [← hqa]
          exact mul_lt_mul_of_pos_left hxa hq
        have h2 := one_div_lt_one_div_of_lt (by positivity) h1
        rw [one_div, one_div, mul_inv] at h2
        exact h2
      · field_simp
  have hsym : ∀ v ∈ Ioi (√(q : ℝ))⁻¹,
      |(q : ℝ)⁻¹ * (-(v ^ 2)⁻¹)| • (‖thetaSeries j (fun n => χ n) ((q : ℝ)⁻¹ * v⁻¹)‖ /
        ((q : ℝ)⁻¹ * v⁻¹)) = ‖thetaSeries j (fun n => χ n) v‖ / v := by
    intro v hv
    have hv0 : 0 < v := ha0.trans hv
    have hφv : (q : ℝ)⁻¹ * v⁻¹ = 1 / (q * v) := by rw [one_div, mul_inv]
    rw [hφv, norm_thetaSeries_inv hχ hpar hprim hv0, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos (inv_pos.2 hq), abs_of_pos (by positivity : (0 : ℝ) < (v ^ 2)⁻¹)]
    field_simp
  have hIa := integrableOn_norm_thetaSeries_div (j := j) (fun n => χ.norm_le_one n) ha0
  have hIoo : IntegrableOn (fun u : ℝ => ‖thetaSeries j (fun n => χ n) u‖ / u)
      (Ioo 0 (√(q : ℝ))⁻¹) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφd hφi]
    exact hIa.congr_fun (fun v hv => (hsym v hv).symm) measurableSet_Ioi
  have heq : ∫ u in Ioo 0 (√(q : ℝ))⁻¹, ‖thetaSeries j (fun n => χ n) u‖ / u =
      ∫ u in Ioi (√(q : ℝ))⁻¹, ‖thetaSeries j (fun n => χ n) u‖ / u := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφd hφi]
    exact setIntegral_congr_fun measurableSet_Ioi hsym
  have hdisj : Disjoint (Ioc 0 (√(q : ℝ))⁻¹) (Ioi (√(q : ℝ))⁻¹) :=
    Set.disjoint_left.2 fun x hx1 hx2 => absurd hx1.2 (not_le.2 hx2)
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha0.le, setIntegral_union hdisj measurableSet_Ioi
    ((integrableOn_Ioc_iff_integrableOn_Ioo).2 hIoo) hIa, integral_Ioc_eq_integral_Ioo, heq,
    two_mul]

end Character

/-- `‖∑ χ(n) g_j(n t)‖ ≤ 3 q e · e^{-t}` for a nontrivial character `χ` mod `q`. -/
lemma norm_gaussianTheta_char_le {j : Fin 2} {q : ℕ} {t : ℝ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (_hpar : χ (-1) = (-1) ^ (j : ℕ)) (ht : 0 < t) :
    ‖gaussianTheta j (fun (n : ℕ) => χ n) t‖ ≤ 3 * q * Real.exp 1 * Real.exp (-t) :=
  norm_gaussianTheta_char_le' hχ ht

/-- `M[∑ χ(n) g_j(n ·)](s) = M[g_j](s) L(χ, s)` on `Re s > 0` for a nontrivial character. -/
lemma mellin_gaussianTheta_char {j : Fin 2} {q : ℕ} {s : ℂ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (_hpar : χ (-1) = (-1) ^ (j : ℕ)) (hs : 0 < s.re) :
    mellin (gaussianTheta j fun (n : ℕ) => χ n) s =
      gaussianMellin j s * DirichletCharacter.LFunction χ s :=
  mellin_gaussianTheta_char' hχ hs

/-- The theta series of a nontrivial character has Mellin transform `M[g_j](s) L(χ, s)` at
`s - 1/2`, for `Re s > 0`. -/
lemma hasMellin_thetaSeries_char {j : Fin 2} {q : ℕ} {s : ℂ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hpar : χ (-1) = (-1) ^ (j : ℕ)) (hs : 0 < s.re) :
    HasMellin (thetaSeries j fun (n : ℕ) => χ n) (s - 2⁻¹)
      (gaussianMellin j s * DirichletCharacter.LFunction χ s) := by
  refine ⟨?_, by rw [mellin_thetaSeries_eq]; exact mellin_gaussianTheta_char hχ hpar hs⟩
  have h := mellinConvergent_of_le_exp (fun t ht => norm_gaussianTheta_char_le' hχ ht)
    (measurable_gaussianTheta (j := j)) hs
  exact IntegrableOn.congr_fun h (fun t ht => (cpow_smul_thetaSeries s ht).symm) measurableSet_Ioi


/-- `∫_0^∞ ‖θ(u)‖ du/u = 2 ∫_{1/√q}^∞ ‖θ(u)‖ du/u` for a primitive character with
`χ(-1) = (-1)^j`. -/
lemma integral_norm_thetaSeries_div {j : Fin 2} {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (hpar : χ (-1) = (-1) ^ (j : ℕ))
    (hprim : χ.IsPrimitive) :
    ∫ (u : ℝ) in Set.Ioi 0, ‖thetaSeries j (fun (n : ℕ) => χ n) u‖ / u =
      2 * ∫ (u : ℝ) in Set.Ioi (√q)⁻¹, ‖thetaSeries j (fun (n : ℕ) => χ n) u‖ / u :=
  integral_norm_thetaSeries_div' hχ hpar hprim

end

end AegisOmega.Twist
