import AegisSplitScaleV1
import AegisSixthSamplesV1

/-!
# A uniform coefficient for the split scale

Write W = exp w. Rounding L up from W^6 adds at most 7 W^12 to the
leading power W^13. The secondary term costs at most 3 W^12 times
the square root of x. This gives a single threshold for all L and x.
-/

namespace AegisOmega.Discrete.Lift
open New Real Filter

theorem price_split (P : Parameters) {c : ℝ} (hc : 275 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ w : ℝ in atTop, ∀ L x : ℝ, 1 ≤ x → 0 < L → L ≤ exp w ^ 6 + 1 →
      275 * (P.q₀.totient:ℝ) * (L^2 * Real.exp (Real.log L / 6)) * √x + (1+L) ≤
        c * Real.exp (13*w) * √x := by
  let a := 275 * (P.q₀.totient:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : 0 < c - a := sub_pos.mpr hc
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop 1,
    Real.tendsto_exp_atTop.eventually_ge_atTop ((7*a + 3)/(c-a))] with w hw hcost
  intro L x hx hl h
  set W := exp w
  have hW : 0 ≤ W := zero_le_one.trans hw
  have hZ : exp (log L / 6) ≤ W + 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    rw [← Real.exp_nat_mul, show ((6:ℕ):ℝ) * (log L / 6) = log L by push_cast; ring,
      Real.exp_log hl]
    refine h.trans ?_
    simpa only [one_pow] using
      pow_add_pow_le hW (zero_le_one : (0:ℝ) ≤ 1) (by decide : (6:ℕ) ≠ 0)
  have h₀ : 1 ≤ W^12 := one_le_pow₀ hw
  have h₆ : W^6 ≤ W^12 := pow_le_pow_right₀ hw (by decide)
  have hmain : L^2 * exp (log L / 6) ≤ W^13 + 7 * W^12 := by
    calc
      _ ≤ (W^6+1)^2 * (W+1) := by gcongr
      _ ≤ _ := by
        have h₁ : W ≤ W^12 := by
          simpa only [pow_one] using pow_le_pow_right₀ hw (by decide : (1:ℕ) ≤ 12)
        have h₇ : W^7 ≤ W^12 := pow_le_pow_right₀ hw (by decide)
        linarith only [h₀, h₁, h₆, h₇]
  have herr : 1+L ≤ 3*W^12*√x :=
    (show 1+L ≤ 3*W^12 by linarith only [h, h₀, h₆]).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hx))
  have hroom : 7*a + 3 ≤ W * (c-a) := (div_le_iff₀ hd).mp hcost
  rw [show Real.exp (13*w) = W^13 by simpa only [Nat.cast_ofNat] using Real.exp_nat_mul w 13]
  calc
    _ ≤ (a * (W^13 + 7*W^12) + 3*W^12) * √x := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain ha)
        (sqrt_nonneg _)) herr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
      linarith only [mul_le_mul_of_nonneg_right hroom (pow_nonneg hW 12)]

#print axioms price_split
end AegisOmega.Discrete.Lift
