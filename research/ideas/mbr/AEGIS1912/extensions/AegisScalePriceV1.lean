import AegisCharactersV1

/-!
# Arithmetic consequence of the finite cost, with all quantifiers
The same fixed rate is used for every subsequent β. No uniformity in
the conductor or the auxiliary prime is needed to exclude a given zero.
-/
namespace AegisOmega.Discrete.Lift
open New Filter Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def arithmeticRate (P : Parameters) : Prop :=
  ∀ᶠ x : ℕ in atTop, (x:ℝ) * primeRemainder P.d P.q₀ x ≤
    fixedCost P * premium P x * √(x:ℝ)

/-- The variable rate is obtained before an exponent is chosen. -/
theorem cap_of_rate (P : Parameters) (h : arithmeticRate P)
    (β : ℝ) (hb : 1/2 < β) : Cap (volume P.d P.q₀) β := by
  have hβ : 0 ≤ β := by linarith
  have hK : 0 ≤ fixedCost P := by unfold fixedCost; positivity
  let C := |centre P.d P.q₀| + density P.q₀
  have hc : 0 ≤ C := add_nonneg (abs_nonneg _) (density_pos _).le
  have htop := tendsto_add_atTop_nat 1
  refine ⟨fixedCost P * 2^β + C, by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ), htop.eventually h,
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp htop).eventually
      (premium_subpower P (sub_pos.mpr hb))] with n hn h₁ h₂
  change premium P (↑(n+1:ℕ)) ≤ (↑(n+1:ℕ):ℝ)^(β-1/2) at h₂
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  push_cast at h₁ h₂
  have hk : ((n:ℝ)+1)*primeRemainder P.d P.q₀ ((n:ℝ)+1) ≤
      fixedCost P * (2:ℝ)^β * (n:ℝ)^β := by
    calc
      _ ≤ fixedCost P * premium P ((n:ℝ)+1) * √((n:ℝ)+1) := h₁
      _ ≤ fixedCost P * ((n:ℝ)+1)^(β-1/2) * √((n:ℝ)+1) := by gcongr
      _ = fixedCost P * ((n:ℝ)+1)^β := by
        rw [mul_assoc,sqrt_eq_rpow,← Real.rpow_add (by positivity),sub_add_cancel]
      _ ≤ _ := by
        rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
        gcongr; linarith
  have hl := (node_interval P.d P.q₀ n).2
  have hu := le_mul_of_one_le_right hc (one_le_rpow hn' hβ)
  unfold C at *
  linarith only [hk,hl,hu,le_abs_self (centre P.d P.q₀)]

/-- The upper input is only on the arithmetically constructed scale. -/
theorem caps_of_scale_cost
    (cost : ∀ {P : Parameters} (D : Data P), D.x ^ exponentAt P D.x ≤ D.logB →
      D.logB ≤ D.x ^ exponentAt P D.x + 1 →
      D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)) :
    allCaps :=
  fun P => cap_of_rate P (variable_integer P cost)

#print axioms cap_of_rate
#print axioms caps_of_scale_cost
end
end AegisOmega.Discrete.Lift
