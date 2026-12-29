/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. See LICENSE in the accompanying package.
AEGIS Ω, adapted from the #92 arithmetic and mesh. See ATTRIBUTION.md.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisFibreIntegerV1

@[expose] public section

/-!
# The integer arithmetic price on an arbitrary unbounded sequence

The input is the signed integer witness. No bound between consecutive abscissae
enters the argument. The number-field arithmetic uses the method of Alpöge
et al., via the Anthropic edition and its AEGIS adaptation.
-/

set_option maxHeartbeats 2400000

namespace AegisOmega.Paired
open New Real Filter AegisOmega.Discrete.Lift

/-- The 26th-power auxiliary cost already fits in one factor of the budget. -/
theorem factor {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, fibrePremium x * √x ≤ x^β := by
  have hβ := sub_pos.mpr hb
  have ht := shorter_top.comp tendsto_log_atTop
  filter_upwards [ht.eventually (splitBudget_small (c := (β-1/2)/13) (by positivity)),
      tendsto_log_atTop.eventually fibre_cut_fits,
      eventually_gt_atTop (1:ℝ)] with x h hcut hx
  have hy := log_pos hx
  have hp := zero_lt_one.trans hx
  have hu : auxExponent (log x) ≤ fibreBudget (log x) := by
    apply exp_le_exp.mp
    rw [exp_auxExponent hy]
    exact (le_add_of_nonneg_right zero_le_one).trans hcut.2
  have hf : fibreBudget (log x) ≤ ((β-1/2)/13)*log x := by
    apply le_trans h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change shorter (log x) ≤ log x
    unfold shorter
    linarith only [hy]
  rw [fibrePremium, Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp,
    ← exp_add, exp_le_exp]
  linarith only [hf,hu]

/-- A bound with the same constant for every choice of sequence and every exponent.
Its threshold can depend on the parameters, exponent and sequence. -/
theorem along (P : Parameters) {n : ℕ → ℕ} (h : Tendsto n atTop atTop)
    {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ j : ℕ in atTop, (n j:ℝ) * primeRemainder P.d P.q₀ (n j) ≤
      (151 * (P.q₀.totient:ℝ) + 1) * (n j:ℝ)^β := by
  filter_upwards [h.eventually (fibre_integer P (lt_add_one (151 * (P.q₀.totient:ℝ)))),
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h).eventually (factor hb)] with j ha hc
  rw [mul_assoc] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left hc (by positivity))

#print axioms factor
#print axioms along

end AegisOmega.Paired
