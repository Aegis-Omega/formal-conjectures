import EtaFricke108

/-!
# Dirichlet series side for `η(6z)η(18z)`

`G τ = η(6τ)η(18τ)` on `ℍ` is periodic with period 1, holomorphic and
zero at `i∞`, so it has a `q`-expansion `G = ∑ c m q^m` (Mathlib). Its
coefficients are `O(m^{1/2})` (from the cusp-form bound for `Δ`), and
`mellin φ s = ∑ Γ(s) c m (2πm/√108)^{-s}` for `Re s > 3/2`.

Not proved here: that `c` equals the coefficients of `L(ψ)`.
-/

open Complex Filter Asymptotics
open UpperHalfPlane hiding I
open scoped Real Manifold Topology

namespace EtaFricke108

local notation "η" => ModularForm.eta

theorem eta_add_one (z : ℂ) : η (z + 1) = cexp (2 * π * I / 24) * η z := by
  have hq : ∀ n, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
    intro n
    simp only [ModularForm.eta_q_eq_cexp]
    rw [show 2 * π * I * ((n : ℂ) + 1) * (z + 1) =
        2 * π * I * ((n : ℂ) + 1) * z + ((n + 1 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  unfold ModularForm.eta
  simp_rw [hq]
  rw [Function.Periodic.qParam, Function.Periodic.qParam, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem eta_add_nat (z : ℂ) (m : ℕ) :
    η (z + m) = cexp (2 * π * I * m / 24) * η z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show z + ((m + 1 : ℕ) : ℂ) = (z + m) + 1 by push_cast; ring, eta_add_one, ih,
      ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem F_add_one (z : ℂ) : F (z + 1) = F z := by
  unfold F
  rw [show 6 * (z + 1) = 6 * z + ((6 : ℕ) : ℂ) by push_cast; ring,
    show 18 * (z + 1) = 18 * z + ((18 : ℕ) : ℂ) by push_cast; ring,
    eta_add_nat, eta_add_nat]
  have h : cexp (2 * π * I * ((6 : ℕ) : ℂ) / 24) * cexp (2 * π * I * ((18 : ℕ) : ℂ) / 24) = 1 := by
    rw [← Complex.exp_add,
      show 2 * π * I * ((6 : ℕ) : ℂ) / 24 + 2 * π * I * ((18 : ℕ) : ℂ) / 24 =
        ((1 : ℕ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_nat_mul_two_pi_mul_I]
  linear_combination (η (6 * z) * η (18 * z)) * h

/-- `F` restricted to the upper half-plane. -/
noncomputable def G (τ : ℍ) : ℂ := F τ

theorem G_periodic : Function.Periodic (G ∘ ofComplex) 1 := by
  intro w
  by_cases hw : 0 < w.im
  · have : 0 < (w + 1).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos this,
      ofComplex_apply_of_im_pos hw, G, coe_mk]
    exact F_add_one w
  · push Not at hw
    have : (w + 1).im ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos this, ofComplex_apply_of_im_nonpos hw]

theorem F_differentiableAt {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ F z := by
  have h6 : (6 * z) ∈ upperHalfPlaneSet := by
    show 0 < (6 * z).im; simp; positivity
  have h18 : (18 * z) ∈ upperHalfPlaneSet := by
    show 0 < (18 * z).im; simp; positivity
  unfold F
  exact ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h6).comp z
    ((differentiableAt_const _).mul differentiableAt_id)).mul
    ((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h18).comp z
    ((differentiableAt_const _).mul differentiableAt_id))

theorem G_mdiff : MDiff G := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  have hz' : 0 < z.im := hz
  refine (F_differentiableAt hz').differentiableWithinAt.congr (fun w hw => ?_) ?_
  · simp [G, ofComplex_apply_of_im_pos (show 0 < w.im from hw)]
  · simp [G, ofComplex_apply_of_im_pos hz']

theorem root24 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 24 ≤ b ^ 24) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).1 h

theorem im_smul (c : ℝ) (τ : ℍ) : ((c : ℂ) * (τ : ℂ)).im = c * τ.im := by simp

/-- Exponential decay of `G` at `i∞`. -/
theorem G_decay : ∃ A K : ℝ, ∀ τ : ℍ, A ≤ τ.im → ‖G τ‖ ≤ K * Real.exp (-2 * π * τ.im) := by
  obtain ⟨A, C, hb⟩ := eta_pow_bound
  refine ⟨|A|, (C ^ 2) ^ ((24 : ℕ)⁻¹ : ℝ), fun τ hτ => ?_⟩
  have hy := τ.im_pos
  have b6 := hb ((6 : ℝ) * (τ : ℂ)) (by rw [im_smul]; positivity)
    (by rw [im_smul]; nlinarith [le_abs_self A])
  have b18 := hb ((18 : ℝ) * (τ : ℂ)) (by rw [im_smul]; positivity)
    (by rw [im_smul]; nlinarith [le_abs_self A])
  rw [im_smul] at b6 b18
  have hK : ((C ^ 2) ^ ((24 : ℕ)⁻¹ : ℝ)) ^ 24 = C ^ 2 :=
    Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have n6 : 0 ≤ ‖η ((6 : ℝ) * (τ : ℂ))‖ ^ 24 := by positivity
  have n18 : 0 ≤ ‖η ((18 : ℝ) * (τ : ℂ))‖ ^ 24 := by positivity
  apply root24 (norm_nonneg _) (by positivity)
  rw [mul_pow, hK, ← Real.exp_nat_mul]
  calc ‖G τ‖ ^ 24 = ‖η ((6 : ℝ) * (τ : ℂ))‖ ^ 24 * ‖η ((18 : ℝ) * (τ : ℂ))‖ ^ 24 := by
        simp [G, F, mul_pow]
    _ ≤ (C * Real.exp (-2 * π * (6 * τ.im))) * (C * Real.exp (-2 * π * (18 * τ.im))) :=
        mul_le_mul b6 b18 n18 (n6.trans b6)
    _ = C ^ 2 * Real.exp (((24 : ℕ) : ℝ) * (-2 * π * τ.im)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add, sq]
        congr 2
        push_cast
        ring

/-- `|η z|^24 = |Δ z| ≤ D / (Im z)^6` everywhere on `ℍ` (cusp-form bound for `Δ`). -/
theorem eta_pow_bound_all : ∃ D : ℝ, ∀ z : ℂ, 0 < z.im → ‖η z‖ ^ 24 ≤ D / z.im ^ 6 := by
  obtain ⟨D, hD⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  refine ⟨D, fun z hz => ?_⟩
  have h := hD ⟨z, hz⟩
  have e : (z.im) ^ (((12 : ℤ) : ℝ) / 2) = z.im ^ 6 := by
    rw [show (((12 : ℤ) : ℝ) / 2) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [CuspForm.coe_discriminant, ModularForm.discriminant, norm_pow] at h
  have h' : ‖η z‖ ^ 24 ≤ D / z.im ^ (((12 : ℤ) : ℝ) / 2) := h
  rwa [e] at h'

/-- `|G τ| ≤ K (Im τ)^{-1/2}` on all of `ℍ`. -/
theorem G_bound_all : ∃ K : ℝ, ∀ τ : ℍ, ‖G τ‖ ≤ K * τ.im ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨D, hD⟩ := eta_pow_bound_all
  refine ⟨(D ^ 2 / 108 ^ 6) ^ ((24 : ℕ)⁻¹ : ℝ), fun τ => ?_⟩
  have hy := τ.im_pos
  have b6 := hD ((6 : ℝ) * (τ : ℂ)) (by rw [im_smul]; positivity)
  have b18 := hD ((18 : ℝ) * (τ : ℂ)) (by rw [im_smul]; positivity)
  rw [im_smul] at b6 b18
  have n6 : 0 ≤ ‖η ((6 : ℝ) * (τ : ℂ))‖ ^ 24 := by positivity
  have n18 : 0 ≤ ‖η ((18 : ℝ) * (τ : ℂ))‖ ^ 24 := by positivity
  have hD0 : 0 ≤ D := by
    have h6p : (0 : ℝ) < (6 * τ.im) ^ 6 := by positivity
    have := mul_nonneg (n6.trans b6) h6p.le
    rwa [div_mul_cancel₀ _ h6p.ne'] at this
  have hK : ((D ^ 2 / 108 ^ 6) ^ ((24 : ℕ)⁻¹ : ℝ)) ^ 24 = D ^ 2 / 108 ^ 6 :=
    Real.rpow_inv_natCast_pow (by positivity) (by norm_num)
  have hr : (τ.im ^ (-(1 / 2 : ℝ))) ^ 24 = 1 / τ.im ^ 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num
  apply root24 (norm_nonneg _) (by positivity)
  rw [mul_pow, hK, hr]
  calc ‖G τ‖ ^ 24 = ‖η ((6 : ℝ) * (τ : ℂ))‖ ^ 24 * ‖η ((18 : ℝ) * (τ : ℂ))‖ ^ 24 := by
        simp [G, F, mul_pow]
    _ ≤ (D / (6 * τ.im) ^ 6) * (D / (18 * τ.im) ^ 6) :=
        mul_le_mul b6 b18 n18 (n6.trans b6)
    _ = D ^ 2 / 108 ^ 6 * (1 / τ.im ^ 12) := by
        field_simp
        ring

theorem G_isZeroAtImInfty : IsZeroAtImInfty G := by
  obtain ⟨A, K, hd⟩ := G_decay
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  have hexp : Tendsto (fun τ : ℍ => K * Real.exp (-2 * π * τ.im)) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -2 * π * x) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    have : Tendsto (fun x : ℝ => K * Real.exp (-2 * π * x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K
    exact this.comp him
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually (eventually_ge_atTop A)] with τ hτ
  exact hd τ hτ

theorem G_bdd : IsBoundedAtImInfty G := G_isZeroAtImInfty.isBoundedAtImInfty

/-- The `q`-expansion coefficients of `G = η(6τ)η(18τ)`. -/
noncomputable def c (m : ℕ) : ℂ := (qExpansion 1 G).coeff m

theorem c_zero : c 0 = 0 := by
  rw [c, qExpansion_coeff_zero one_pos
    (analyticAt_cuspFunction_zero one_pos G_periodic G_mdiff G_bdd) G_periodic,
    G_isZeroAtImInfty.valueAtInfty_eq_zero]

/-- `c m = O(m^{1/2})`. -/
theorem c_bound : ∃ B : ℝ, ∀ m : ℕ, 0 < m → ‖c m‖ ≤ B * (m : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK⟩ := G_bound_all
  refine ⟨Real.exp (2 * π) * K, fun m hm => ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : (0 : ℝ) < 1 / m := by positivity
  rw [c, qExpansion_coeff_eq_intervalIntegral one_pos G_periodic G_mdiff G_bdd m ht]
  have hpt : ∀ u : ℝ, ‖1 / Function.Periodic.qParam 1 ((u : ℂ) + ((1 / m : ℝ) : ℂ) * I) ^ m *
      G ⟨(u : ℂ) + ((1 / m : ℝ) : ℂ) * I, by simpa using ht⟩‖ ≤
      Real.exp (2 * π) * K * (m : ℝ) ^ (1 / 2 : ℝ) := by
    intro u
    set τ : ℍ := ⟨(u : ℂ) + ((1 / m : ℝ) : ℂ) * I, by simpa using ht⟩ with hτdef
    have hτc : (τ : ℂ) = (u : ℂ) + ((1 / m : ℝ) : ℂ) * I := rfl
    have hτim : τ.im = 1 / m := by
      rw [← UpperHalfPlane.coe_im, hτc]; simp
    rw [← hτc, norm_mul, norm_div, norm_one, norm_pow, Function.Periodic.norm_qParam,
      UpperHalfPlane.coe_im, hτim]
    have e1 : 1 / Real.exp (-2 * π * (1 / (m : ℝ)) / 1) ^ m = Real.exp (2 * π) := by
      rw [← Real.exp_nat_mul, one_div (Real.exp _), ← Real.exp_neg]
      congr 1
      field_simp
    rw [e1]
    have hG := hK τ
    rw [hτim] at hG
    have e2 : (1 / (m : ℝ)) ^ (-(1 / 2 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [one_div, Real.inv_rpow hmpos.le, Real.rpow_neg hmpos.le, inv_inv]
    rw [e2] at hG
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (fun u _ => hpt u)
  simp only [ofReal_one, div_one, one_mul, sub_zero, abs_one, mul_one] at hint ⊢
  exact hint

/-- `φ t = ∑ c m exp(-2πm t/√108)` (the `q`-expansion on the imaginary axis). -/
theorem φ_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun m : ℕ => c m * ((Real.exp (-(2 * π * m / Real.sqrt 108) * t) : ℝ) : ℂ))
      (φ t) := by
  have h108 : 0 < Real.sqrt 108 := by positivity
  have hs : 0 < t / Real.sqrt 108 := div_pos ht h108
  let τ : ℍ := ⟨I * ((t / Real.sqrt 108 : ℝ) : ℂ), by simpa using hs⟩
  have h := hasSum_qExpansion one_pos G_periodic G_mdiff G_bdd τ
  have hG : G τ = φ t := rfl
  rw [hG] at h
  convert h using 2 with m
  rw [smul_eq_mul, c]
  congr 1
  simp only [Function.Periodic.qParam, τ]
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  have hr : ((Real.sqrt 108 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h108.ne'
  push_cast
  field_simp
  linear_combination (-((m : ℂ) * t)) * I_sq

/-- Mellin transform of `φ` as a Dirichlet series, for `Re s > 3/2`:
`mellin φ s = ∑ Γ(s) c m / (2πm/√108)^s`. -/
theorem mellin_φ_hasSum (s : ℂ) (hs : 3 / 2 < s.re) :
    HasSum (fun m : ℕ => Gamma s * c m / ((2 * π * m / Real.sqrt 108 : ℝ) : ℂ) ^ s)
      (mellin φ s) := by
  have h108 : 0 < Real.sqrt 108 := by positivity
  have hs0 : 0 < s.re := by linarith
  obtain ⟨B, hB⟩ := c_bound
  have hκ : 0 < 2 * π / Real.sqrt 108 := by positivity
  refine hasSum_mellin (p := fun m : ℕ => 2 * π * m / Real.sqrt 108) ?_ hs0 ?_ ?_
  · intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · left; exact c_zero
    · right; positivity
  · intro t ht
    exact φ_hasSum t ht
  · -- summability of `‖c m‖ / p m ^ σ`
    have hsum : Summable (fun m : ℕ =>
        |B| / (2 * π / Real.sqrt 108) ^ s.re * (m : ℝ) ^ (1 / 2 - s.re)) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hsum
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [c_zero, norm_zero, CharP.cast_eq_zero, zero_div]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
      have hp : 2 * π * (m : ℝ) / Real.sqrt 108 = (2 * π / Real.sqrt 108) * m := by ring
      rw [hp, Real.mul_rpow hκ.le hmpos.le, Real.rpow_sub hmpos, div_le_iff₀ (by positivity)]
      calc ‖c m‖ ≤ |B| * (m : ℝ) ^ (1 / 2 : ℝ) :=
            (hB m hm).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
        _ = |B| / (2 * π / Real.sqrt 108) ^ s.re * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ s.re) *
            ((2 * π / Real.sqrt 108) ^ s.re * (m : ℝ) ^ s.re) := by
          field_simp

end EtaFricke108

#print axioms EtaFricke108.mellin_φ_hasSum
#print axioms EtaFricke108.c_bound
