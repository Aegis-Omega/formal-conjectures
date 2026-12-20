import AegisExplicitLossV1
import AegisWidePrimesV1
import AegisUniformTailV1

/-!
# One choice of arithmetic data on the variable scale

This uses the unconditional finite data assembly from Alpöge, Anthropic
readable edition, New/Reduction/Data/Existence.lean. Both place sets, the
prime level and the auxiliary real endpoint belong to that single datum.
-/
namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The moving exponent simultaneously pays for the field, the prime
windows and the large auxiliary endpoint. No zero location input. -/
theorem variable_data (P : Parameters) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.natX = x ∧
      (x:ℝ) ^ (exponentAt P x / 6) - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc ((x:ℝ) ^ exponentAt P x) ((x:ℝ) ^ exponentAt P x + 1) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  filter_upwards [ht.eventually (variable_scale P),
    ((budget_top P).comp ht).eventually (wide_primes _ hf),
    eventually_gt_atTop (1:ℕ)] with x hs hp hx
  obtain ⟨n,hn,hscale⟩ := hs
  obtain ⟨m,r,s,b,T,g,α,N,β,hadm⟩ := hscale.exists_isAdmissibleData (hp n hn)
  obtain ⟨D,fields,hy,hL⟩ := hadm.exists_hasFields hscale
  have hr := rate P (show 1 < (x:ℝ) by exact_mod_cast hx)
  refine ⟨D,fields.natX_eq,?_,?_⟩
  · rw [hr.1]; exact hy
  · rw [hr.2.1]; exact hL

/-- A single threshold works for every admissible choice of secondary v
above the moving cutoff. -/
theorem variable_secondary (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, exp (budget P (log x)) - 1 ≤ v →
      x * primeRemainder P.d P.q₀ (exp v) ≤ 1 ∧
      -(x * primeRemainder P.d 1 (exp v)) ≤ 1 := by
  have hc : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hc
    rw [h] at hw
    norm_num at hw
  obtain ⟨V,hV⟩ := eventually_atTop.mp
    ((uniform_tail hd hc).and (uniform_tail hd (Nat.coprime_one_left _)))
  have ht := (Real.tendsto_exp_atTop.comp (budget_top P)).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (V+1), Real.tendsto_log_atTop.eventually
    (secondary_exponent P), eventually_ge_atTop (1:ℝ)] with x hv he hx
  intro v h
  change V+1 ≤ exp (budget P (log x)) at hv
  have hh := hV v (by linarith)
  have hx' := zero_le_one.trans hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx').trans (hh.1 x hx (he v h)),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx').trans (hh.2 x hx (he v h))

/-- Exact signed estimate. Only demands the price for a datum on the
prescribed moving scale. -/
theorem variable_integer (P : Parameters)
    (balance : ∀ (D : Data P), D.x ^ exponentAt P D.x ≤ D.logB →
      D.logB ≤ D.x ^ exponentAt P D.x + 1 →
      D.m * D.totalRemainder ≤ 45 * (D.errorUnit * D.logB)) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ) * primeRemainder P.d P.q₀ x ≤
      fixedCost P * premium P x * √(x:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [variable_data P, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (variable_secondary P), ((budget_top P).comp ht).eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℕ)] with x hd hs hw hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have he : 0 < exponentAt P x := div_pos (mul_pos (by norm_num) hw) (log_pos hx')
  apply discrete_quote P hx' he hs
  obtain ⟨D,hxD,hy,hL⟩ := hd
  have hdx : D.x = (x:ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have h := balance D
  rw [hdx] at h
  have hp := node_of_balance (ε:=exponentAt P x) D (hdx.symm ▸ hy) (hdx.symm ▸ hL.2)
    (h hL.1 hL.2)
  rwa [hdx] at hp

#print axioms variable_data
#print axioms variable_secondary
#print axioms variable_integer
end
end AegisOmega.Discrete.Lift
