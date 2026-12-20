import AegisSplitRealV1
import AegisSplitLimitV1

/-!
# A common envelope for all fixed conductors

The quantifiers have the order P, C, X₀, x. The threshold X₀ is not
assumed uniform as P varies. All powers of primes and all signs remain
those of New.primeRemainder. The estimate is one-sided.
-/
namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section

/-- Absorb the totient prefactor, with an arbitrarily small increase of
the coefficient of sqrt(log x loglog x). -/
theorem split_envelope (P : Parameters) {C : ℝ} (hc : 13 / 3 * √22 < C) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (C * √(log x * log (log x))) * √x := by
  obtain ⟨b,hb,hbc⟩ := exists_between hc
  let a := 275 * (P.q₀.totient:ℝ) + 1
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun x : ℝ => √(log x * log (log x))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_log_atTop.atTop_mul_atTop₀
        (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))
  filter_upwards [split_real P (lt_add_one (275 * (P.q₀.totient:ℝ))),
    split_above hb, ht.eventually_ge_atTop (log a / (C-b))] with x h h₁ h₂
  have he := (div_le_iff₀ (sub_pos.mpr hbc)).mp h₂
  have h₃ : a * splitPremium x ≤ exp (C * √(log x * log (log x))) := by
    unfold splitPremium
    rw [← Real.log_le_iff_le_exp (by positivity), log_mul ha.ne' (exp_pos _).ne',log_exp]
    linarith only [he,h₁]
  exact h.trans (mul_le_mul_of_nonneg_right h₃ (sqrt_nonneg _))

/-- Same envelope for every P, with an absolute coefficient. -/
theorem split_21 (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (21 * √(log x * log (log x))) * √x := by
  apply split_envelope
  have h : √(22:ℝ) < 63/13 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

/-- Passing to a fixed power is only done after proving the real estimate. -/
theorem split_power (P : Parameters) {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ x ^ β := by
  have a := sub_pos.mpr hb
  have hlog := Real.isLittleO_log_id_atTop.def (show 0 < ((β - 1/2)/21)^2 by positivity)
  filter_upwards [split_21 P, tendsto_log_atTop.eventually hlog,
    eventually_gt_atTop (1:ℝ)] with x h h₁ hx
  have hp := zero_lt_one.trans hx
  have hy := Real.log_pos hx
  rw [id_eq,Real.norm_of_nonneg hy.le] at h₁
  have h₂ : log (log x) ≤ ((β - 1/2)/21)^2 * log x :=
    (le_norm_self _).trans h₁
  have hs : √(log x * log (log x)) ≤ (β-1/2)/21 * log x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact (mul_le_mul_of_nonneg_left h₂ hy.le).trans_eq (by ring)
  apply h.trans
  rw [Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← exp_add, exp_le_exp]
  linarith only [hs]

#print axioms split_envelope
#print axioms split_21
#print axioms split_power
end
end AegisOmega.Discrete.Lift
