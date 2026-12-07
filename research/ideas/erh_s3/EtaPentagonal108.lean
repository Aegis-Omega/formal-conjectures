import EtaDirichlet108

/-!
# Coefficients of `η(6τ)η(18τ)` from Euler's pentagonal theorem

`η(6τ)η(18τ) = q · E(q⁶) · E(q¹⁸)` with `E(x) = ∏ (1 - x^{n+1}) = ∑_{k ∈ ℤ} (-1)^k x^{p(k)}`,
`p(k) = k(3k-1)/2`. Hence the `q`-expansion coefficient `c m` is the sum of `(-1)^{j+k}` over
the pairs `(j, k)` with `1 + 6 p(j) + 18 p(k) = m`.

The complex pentagonal theorem (`hasSum_pentagonal`) is assembled from the pin's
`Pentagonal.tprod_one_sub_pow`; the analytic bounds are those of the newer Mathlib file
`Combinatorics/Enumerative/Pentagonal/EulerFunction.lean`.
-/

open Complex Filter Finset
open UpperHalfPlane hiding I
open scoped Real Manifold Topology

namespace EtaFricke108

section Pent

variable {x : ℂ}

lemma prod_bound (s : Finset ℕ) (hx : ‖x‖ < 1) :
    ∏ i ∈ s, (1 + ‖x‖ ^ i) ≤ Real.exp (1 - ‖x‖)⁻¹ := by
  calc ∏ i ∈ s, (1 + ‖x‖ ^ i) ≤ ∏ i ∈ s, Real.exp (‖x‖ ^ i) :=
        prod_le_prod (fun i _ ↦ by positivity)
          (fun i _ ↦ by linarith [Real.add_one_le_exp (‖x‖ ^ i)])
    _ = Real.exp (∑ i ∈ s, ‖x‖ ^ i) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (1 - ‖x‖)⁻¹ := by
        rw [Real.exp_le_exp, ← tsum_geometric_of_lt_one (norm_nonneg _) hx]
        exact (summable_geometric_of_lt_one (norm_nonneg _) hx).sum_le_tsum s
          (fun _ _ ↦ by positivity)

lemma pow_mul_prod_bound (k n : ℕ) (hx : ‖x‖ < 1) :
    ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      ‖x‖ ^ ((k + 1) * n) * Real.exp (1 - ‖x‖)⁻¹ := by
  grw [norm_mul_le, Finset.norm_prod_le, norm_pow_le]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  trans ∏ i ∈ Ico (k + 1) (n + 1 + (k + 1)), (1 + ‖x‖ ^ i)
  · rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    gcongr
    grw [norm_sub_le, norm_one, norm_pow_le, add_right_comm]
  exact prod_bound _ hx

lemma summable_norm_pow_mul_prod (k : ℕ) (hx : ‖x‖ < 1) :
    Summable fun n ↦ ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ := by
  refine (Summable.mul_right _ ?_).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (pow_mul_prod_bound k · hx)
  simp_rw [pow_mul]
  apply summable_geometric_of_lt_one (by simp)
  exact (pow_lt_one_iff_of_nonneg (by simp) (by simp)).mpr hx

lemma tsum_pow_mul_prod_bound (k : ℕ) (hx : ‖x‖ < 1) :
    ‖∑' n, x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      (1 - ‖x‖)⁻¹ * Real.exp (1 - ‖x‖)⁻¹ := by
  refine tsum_of_norm_bounded (g := fun n ↦ ‖x‖ ^ n * Real.exp (1 - ‖x‖)⁻¹) ?_ fun n ↦ ?_
  · rw [← tsum_geometric_of_lt_one (by simp) hx]
    exact (summable_geometric_of_lt_one (by simp) hx).hasSum.mul_right _
  · apply (pow_mul_prod_bound k n hx).trans
    gcongr ?_ * ?_
    · grind [mul_comm, pow_mul, pow_le_of_le_one (by simp) (pow_le_one₀ (by simp) hx.le)]

lemma multipliable_one_sub_pow_add (k : ℕ) (hx : ‖x‖ < 1) :
    Multipliable (fun n ↦ 1 - x ^ (n + k + 1)) := by
  have := _root_.multipliable_one_add_of_summable (f := fun n ↦ -x ^ (n + k + 1)) (by
    simp only [norm_neg, norm_pow, norm_mul, pow_add]
    exact ((summable_geometric_of_lt_one (by simp) hx).mul_right _).mul_right _)
  simpa [sub_eq_add_neg] using this

lemma summable_norm_pentagonal (hx : ‖x‖ < 1) :
    Summable fun k : ℤ ↦ ‖x‖ ^ pentagonal k :=
  (summable_geometric_of_lt_one (norm_nonneg x) hx).comp_injective pentagonal_injective

lemma norm_negOnePow_mul (k : ℤ) (y : ℂ) : ‖(k.negOnePow : ℂ) * y‖ = ‖y‖ := by
  rcases Int.units_eq_one_or k.negOnePow with h | h <;> simp [h]

lemma summable_pentagonal (hx : ‖x‖ < 1) :
    Summable fun k : ℤ ↦ (k.negOnePow : ℂ) * x ^ pentagonal k :=
  Summable.of_norm_bounded (summable_norm_pentagonal hx)
    fun k ↦ by simp only [norm_negOnePow_mul, norm_pow, le_refl]

/-- **Euler's pentagonal theorem** on the unit disc of `ℂ`. -/
theorem hasSum_pentagonal (hx : ‖x‖ < 1) :
    HasSum (fun k : ℤ ↦ (k.negOnePow : ℂ) * x ^ pentagonal k) (∏' n : ℕ, (1 - x ^ (n + 1))) := by
  set f := fun k : ℤ ↦ (k.negOnePow : ℂ) * x ^ pentagonal k
  have hs := (summable_pentagonal hx).hasSum
  have hneg : HasSum (f ∘ Equiv.neg ℤ) (∑' k, f k) := (Equiv.neg ℤ).hasSum_iff.mpr hs
  have hpair := hneg.nat_add_neg_add_one
  have hpair' : HasSum (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)))
      (∑' k, f k) := by
    convert hpair using 1
    funext k
    simp only [f, Function.comp_apply, Equiv.neg_apply, neg_neg, Int.negOnePow_neg,
      Int.negOnePow_succ, Int.coe_negOnePow_natCast, Units.val_neg, Int.cast_neg]
    push_cast
    ring
  have key := Pentagonal.tprod_one_sub_pow (x := x)
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
    (fun k ↦ (summable_norm_pow_mul_prod k hx).of_norm)
    (multipliable_one_sub_pow_add · hx) hpair'.summable (by
      apply Tendsto.zero_mul_isBoundedUnder_le
      · refine isBoundedUnder_le_mul_tendsto_zero ⟨1, by simp⟩ ?_
        apply (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
        rw [tendsto_atTop_atTop]
        exact fun k ↦ ⟨k, fun n hn ↦ hn.trans (by grind)⟩
      · exact isBoundedUnder_of ⟨_, fun k ↦ tsum_pow_mul_prod_bound k hx⟩)
  rw [key, hpair'.tsum_eq]
  exact hs

end Pent

/-- Sign and exponent attached to a pair `(j, k)`. -/
def expo (p : ℤ × ℤ) : ℕ := 1 + 6 * pentagonal p.1 + 18 * pentagonal p.2

def sgn (p : ℤ × ℤ) : ℂ := ((p.1.negOnePow : ℂ) * (p.2.negOnePow : ℂ))

/-- Coefficient predicted by the pentagonal theorem. -/
noncomputable def d (m : ℕ) : ℂ := ∑' p : expo ⁻¹' {m}, sgn p

lemma qParam_pow (τ : ℍ) (a : ℕ) :
    Function.Periodic.qParam 1 (τ : ℂ) ^ a = cexp (2 * π * I * (a * (τ : ℂ))) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma eta_prod (τ : ℍ) (a : ℕ) :
    ∏' n : ℕ, (1 - ModularForm.eta_q n (a * (τ : ℂ))) =
      ∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ a) ^ (n + 1)) := by
  congr 1; funext n
  rw [ModularForm.eta_q_eq_pow, qParam_pow]

theorem G_eq (τ : ℍ) :
    G τ = Function.Periodic.qParam 1 (τ : ℂ) *
      ((∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ 6) ^ (n + 1))) *
        (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (τ : ℂ) ^ 18) ^ (n + 1)))) := by
  have h6 := eta_prod τ 6
  have h18 := eta_prod τ 18
  push_cast at h6 h18
  simp only [G, F, ModularForm.eta]
  rw [h6, h18]
  have hq : Function.Periodic.qParam 24 (6 * (τ : ℂ)) * Function.Periodic.qParam 24 (18 * (τ : ℂ))
      = Function.Periodic.qParam 1 (τ : ℂ) := by
    simp only [Function.Periodic.qParam, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← hq]; ring

lemma norm_qParam_pow_lt (τ : ℍ) (a : ℕ) (ha : a ≠ 0) :
    ‖Function.Periodic.qParam 1 (τ : ℂ) ^ a‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _)
    (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos) ha

lemma hasSum_prod_aux {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun p : ℤ × ℤ ↦ sgn p * q ^ expo p)
      (q * ((∏' n : ℕ, (1 - (q ^ 6) ^ (n + 1))) * (∏' n : ℕ, (1 - (q ^ 18) ^ (n + 1))))) := by
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hq18 : ‖q ^ 18‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have hn6 : Summable fun k : ℤ ↦ ‖((k.negOnePow : ℂ) * (q ^ 6) ^ pentagonal k)‖ :=
    (summable_norm_pentagonal hq6).congr fun k ↦ by simp only [norm_negOnePow_mul, norm_pow]
  have hn18 : Summable fun k : ℤ ↦ ‖((k.negOnePow : ℂ) * (q ^ 18) ^ pentagonal k)‖ :=
    (summable_norm_pentagonal hq18).congr fun k ↦ by simp only [norm_negOnePow_mul, norm_pow]
  set a : ℤ → ℂ := fun k ↦ (k.negOnePow : ℂ) * (q ^ 6) ^ pentagonal k with ha
  set b : ℤ → ℂ := fun k ↦ (k.negOnePow : ℂ) * (q ^ 18) ^ pentagonal k with hb
  have hsm : Summable fun x : ℤ × ℤ ↦ a x.1 * b x.2 :=
    summable_mul_of_summable_norm (f := a) (g := b) hn6 hn18
  have hprod := (HasSum.mul (f := a) (g := b) (hasSum_pentagonal hq6) (hasSum_pentagonal hq18)
    hsm).mul_left q
  refine hprod.congr_fun fun p ↦ ?_
  simp only [ha, hb, sgn, expo, pow_add, pow_mul, pow_one]
  ring

theorem hasSum_G (τ : ℍ) :
    HasSum (fun p : ℤ × ℤ ↦ sgn p * Function.Periodic.qParam 1 (τ : ℂ) ^ expo p) (G τ) := by
  rw [G_eq]
  exact hasSum_prod_aux (Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos)

theorem hasSum_d (τ : ℍ) :
    HasSum (fun m : ℕ ↦ d m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (G τ) := by
  have h := (hasSum_G τ).tsum_fiberwise expo
  have e : (fun m : ℕ ↦ d m • Function.Periodic.qParam 1 (τ : ℂ) ^ m) = fun m ↦
      ∑' p : expo ⁻¹' {m}, sgn p * Function.Periodic.qParam 1 (τ : ℂ) ^ expo p := by
    funext m
    rw [smul_eq_mul, d, ← tsum_mul_right]
    exact tsum_congr fun p ↦ by rw [show expo p = m from p.2]
  rw [e]
  exact h

/-- **Coefficients of `η(6τ)η(18τ)`.** `c m = ∑_{1 + 6 p(j) + 18 p(k) = m} (-1)^{j+k}`. -/
theorem c_eq_d (m : ℕ) : c m = d m := by
  have ha := analyticAt_cuspFunction_zero one_pos G_periodic G_mdiff G_bdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos ha hasSum_d).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos ha
    (hasSum_qExpansion one_pos G_periodic G_mdiff G_bdd)).hasFPowerSeriesAt
  simpa [c] using (congr_arg (FormalMultilinearSeries.coeff · m)
    (h1.eq_formalMultilinearSeries h2)).symm

end EtaFricke108
