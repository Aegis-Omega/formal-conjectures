import Mathlib

/-!
# Functional equation of `η(6z)η(18z)` (level 108, weight 1)

From the eta inversion `ModularForm.eta_comp_eq_csqrt_I_inv` alone:
on the imaginary axis `F(i/(108 s)) = √108 · s · F(i s)` for
`F z = η(6z) η(18z)`. With `φ t = F(i t / √108)` this is `φ(1/t) = t φ(t)`,
and Mathlib's Mellin FE-pair machinery gives `Λ(1 - s) = Λ(s)` for
`Λ = mellin φ`.

Not proved here: that the Dirichlet coefficients of `F` are those of the
Hecke character `ψ` (binding), and anything about the critical line.
-/

open Complex Filter Asymptotics
open scoped Real

namespace EtaFricke108

local notation "η" => ModularForm.eta

/-- Eta inversion on the imaginary axis: `η(i/r) = √r · η(i r)`. -/
theorem eta_I_div (r : ℝ) (hr : 0 < r) :
    η (I / r) = (Real.sqrt r : ℂ) * η (I * r) := by
  have hz : (I * r) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < (I * (r : ℂ)).im
    simpa using hr
  have h := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : -1 / (I * r) = I / r := by
    field_simp
    rw [I_sq]
  have e2 : Complex.sqrt (I * r) = Complex.sqrt I * (Real.sqrt r : ℂ) := by
    rw [mul_comm I, _root_.sqrt_eq_exp (mul_ne_zero hr' I_ne_zero),
      _root_.sqrt_eq_exp I_ne_zero, Complex.log_ofReal_mul hr I_ne_zero, add_div,
      Complex.exp_add, mul_comm]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, Complex.ofReal_exp]
    push_cast; ring_nf
  rw [e1, e2] at h
  rw [h]
  have hI : Complex.sqrt I ≠ 0 := by
    rw [_root_.sqrt_eq_exp I_ne_zero]; exact Complex.exp_ne_zero _
  field_simp


/-- The weight-one eta quotient `F z = η(6z) η(18z)` of level 108. -/
noncomputable def F (z : ℂ) : ℂ := η (6 * z) * η (18 * z)

/-- Fricke relation for `F` on the imaginary axis. -/
theorem F_fricke_axis (s : ℝ) (hs : 0 < s) :
    F (I / ((108 * s : ℝ) : ℂ)) = ((Real.sqrt 108 * s : ℝ) : ℂ) * F (I * s) := by
  unfold F
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h1 : 6 * (I / ((108 * s : ℝ) : ℂ)) = I / ((18 * s : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have h2 : 18 * (I / ((108 * s : ℝ) : ℂ)) = I / ((6 * s : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [h1, h2, eta_I_div _ (by positivity), eta_I_div _ (by positivity)]
  have h3 : I * ((18 * s : ℝ) : ℂ) = 18 * (I * s) := by push_cast; ring
  have h4 : I * ((6 * s : ℝ) : ℂ) = 6 * (I * s) := by push_cast; ring
  rw [h3, h4]
  have hsq : Real.sqrt (18 * s) * Real.sqrt (6 * s) = Real.sqrt 108 * s := by
    rw [← Real.sqrt_mul (by positivity), show 18 * s * (6 * s) = 108 * s ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le]
  have hc : ((Real.sqrt (18 * s) : ℝ) : ℂ) * ((Real.sqrt (6 * s) : ℝ) : ℂ) =
      ((Real.sqrt 108 * s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq]
  linear_combination (η (6 * (I * (s : ℂ))) * η (18 * (I * (s : ℂ)))) * hc

/-- `F` along the imaginary axis, rescaled so that the Fricke involution is `t ↦ 1/t`. -/
noncomputable def φ (t : ℝ) : ℂ := F (I * ((t / Real.sqrt 108 : ℝ) : ℂ))

/-- `φ(1/t) = t φ(t)`: weight one, root number one. -/
theorem φ_feq (t : ℝ) (ht : 0 < t) : φ (1 / t) = (t : ℂ) * φ t := by
  have h108 : (0 : ℝ) < Real.sqrt 108 := by positivity
  have hsq : Real.sqrt 108 * Real.sqrt 108 = 108 := Real.mul_self_sqrt (by norm_num)
  have key := F_fricke_axis _ (div_pos ht h108)
  unfold φ
  have e : I * (((1 / t) / Real.sqrt 108 : ℝ) : ℂ) =
      I / ((108 * (t / Real.sqrt 108) : ℝ) : ℂ) := by
    congr 1
    have hc : ((Real.sqrt 108 : ℝ) : ℂ) ^ 2 = 108 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hr' : ((Real.sqrt 108 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h108.ne'
    push_cast
    field_simp
    linear_combination (-1 : ℂ) * hc
  rw [e, key]
  congr 1
  push_cast
  field_simp

/-- `|η z|^24 = |Δ z|` decays like `exp(-2π Im z)` (from Mathlib's cusp-form decay of `Δ`). -/
theorem eta_pow_bound : ∃ A C : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im →
    ‖η z‖ ^ 24 ≤ C * Real.exp (-2 * π * z.im) := by
  have h := CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant one_pos
    one_mem_strictPeriods_SL
  obtain ⟨C, hC⟩ := h.bound
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).1 hC
  refine ⟨A, C, fun z hz hAz => ?_⟩
  have h1 := hA ⟨z, hz⟩ hAz
  simpa [ModularForm.discriminant, norm_pow, Real.abs_exp] using h1

/-- Exponential decay of `φ`. -/
theorem φ_isBigO_exp :
    φ =O[atTop] (fun t : ℝ => Real.exp (-(2 * π / Real.sqrt 108) * t)) := by
  obtain ⟨A, C, hb⟩ := eta_pow_bound
  have h108 : 0 < Real.sqrt 108 := by positivity
  apply IsBigO.of_pow (n := 24) (by norm_num)
  refine IsBigO.of_bound (C ^ 2) ?_
  filter_upwards [eventually_ge_atTop (|A| * Real.sqrt 108), eventually_gt_atTop 0]
    with t hA ht
  have hs : 0 < t / Real.sqrt 108 := div_pos ht h108
  have hAs : |A| ≤ t / Real.sqrt 108 := by rwa [le_div_iff₀ h108]
  have im6 : (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im = 6 * (t / Real.sqrt 108) := by
    simp
  have im18 : (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im = 18 * (t / Real.sqrt 108) := by
    simp
  have b6 := hb _ (by rw [im6]; positivity)
    (by rw [im6]; nlinarith [le_abs_self A])
  have b18 := hb _ (by rw [im18]; positivity)
    (by rw [im18]; nlinarith [le_abs_self A])
  rw [im6] at b6
  rw [im18] at b18
  have n6 : 0 ≤ ‖η (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))‖ ^ 24 := by positivity
  have n18 : 0 ≤ ‖η (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))‖ ^ 24 := by positivity
  simp only [Pi.pow_apply, norm_pow, φ, F, norm_mul, mul_pow, Real.norm_eq_abs, Real.abs_exp]
  calc ‖η (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))‖ ^ 24 *
        ‖η (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))‖ ^ 24
      ≤ (C * Real.exp (-2 * π * (6 * (t / Real.sqrt 108)))) *
        (C * Real.exp (-2 * π * (18 * (t / Real.sqrt 108)))) :=
        mul_le_mul b6 b18 n18 (n6.trans b6)
    _ = C ^ 2 * Real.exp (-(2 * π / Real.sqrt 108) * t) ^ 24 := by
        rw [← Real.exp_nat_mul, mul_mul_mul_comm, ← Real.exp_add, sq]
        congr 2
        push_cast
        field_simp
        ring

theorem φ_isBigO_rpow (r : ℝ) : (fun t => φ t - 0) =O[atTop] (· ^ r) := by
  simp only [sub_zero]
  exact φ_isBigO_exp.trans (isLittleO_exp_neg_mul_rpow_atTop (by positivity) r).isBigO

theorem φ_continuousOn : ContinuousOn φ (Set.Ioi 0) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have h108 : 0 < Real.sqrt 108 := by positivity
  have hs : 0 < t / Real.sqrt 108 := div_pos ht h108
  have h6 : (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im
    rw [show (6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im = 6 * (t / Real.sqrt 108) by simp]
    positivity
  have h18 : (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im
    rw [show (18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ))).im = 18 * (t / Real.sqrt 108) by simp]
    positivity
  have hc : Continuous fun t : ℝ => I * ((t / Real.sqrt 108 : ℝ) : ℂ) := by fun_prop
  have e6 := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h6).continuousAt
  have e18 := (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h18).continuousAt
  unfold φ F
  exact (e6.comp (f := fun t : ℝ => 6 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))
    (continuous_const.mul hc).continuousAt).mul
    (e18.comp (f := fun t : ℝ => 18 * (I * ((t / Real.sqrt 108 : ℝ) : ℂ)))
      (continuous_const.mul hc).continuousAt)

/-- The Mellin FE-pair of `φ`: `f = g = φ`, weight `1`, root number `1`. -/
noncomputable def pair : WeakFEPair ℂ where
  f := φ
  g := φ
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := φ_continuousOn.locallyIntegrableOn measurableSet_Ioi
  hg_int := φ_continuousOn.locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq x hx := by
    rw [φ_feq x hx]
    simp
  hf_top r := φ_isBigO_rpow r
  hg_top r := φ_isBigO_rpow r

theorem pair_strong : IsStrongFEPair pair := ⟨rfl, rfl⟩

/-- `Λ(s) := ∫₀^∞ φ(t) t^{s-1} dt` is entire. -/
theorem mellin_φ_differentiable : Differentiable ℂ (mellin φ) := by
  have := pair_strong.differentiable_Λ
  rwa [pair_strong.Λ_eq] at this

/-- Functional equation `Λ(1 - s) = Λ(s)` for `η(6z)η(18z)`. -/
theorem mellin_φ_feq (s : ℂ) : mellin φ (1 - s) = mellin φ s := by
  have h := pair.functional_equation s
  have h1 : pair.Λ = mellin φ := pair_strong.Λ_eq
  have h2 : pair.symm.Λ = mellin φ := pair_strong.symm_Λ_eq
  rw [h1, h2] at h
  simpa [pair] using h

end EtaFricke108

#print axioms EtaFricke108.mellin_φ_feq
#print axioms EtaFricke108.mellin_φ_differentiable
