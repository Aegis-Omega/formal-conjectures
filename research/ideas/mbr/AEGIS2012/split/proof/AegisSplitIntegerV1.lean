import AegisSplitAssemblyV1
import AegisSplitPlacesV1
import AegisSplitPrimeV1
import AegisSplitPriceV1
import AegisWidePrimesV1
import AegisUniformTailV1

/-!
# One datum, independent dimensions, and the original signed arithmetic sum

Apply the earlier AEGIS window and uniform tail estimates, obtained using
Alpöge's prime-window arguments (Anthropic edition), at a new common scale.
The two dimensions have different purposes, but all prices are incurred by
one admissible datum. Only the threshold and prefactor depend on P.
-/
namespace AegisOmega.Discrete.Lift
open New New.Data Real Filter Finset
noncomputable section

/-- No modulus parameter occurs in the profile. -/
def splitPremium (x : ℝ) := exp (13 * splitBudget (log x))

theorem split_premium_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, splitPremium x ≤ x ^ δ := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually
    (splitBudget_small (show 0 < δ / 13 by positivity))] with x hx hw
  rw [splitPremium, rpow_def_of_pos hx, exp_le_exp]
  linarith

/-- The same secondary cutoff controls both signs, uniformly for all
permitted secondary arguments beyond that cutoff. -/
theorem split_secondary (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, exp (splitBudget (log x)) - 1 ≤ v →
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
  have ht := (Real.tendsto_exp_atTop.comp splitBudget_top).comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually_ge_atTop (V + 1),
    Real.tendsto_log_atTop.eventually split_secondary_exponent,
    eventually_ge_atTop (1:ℝ)] with x hv he hx
  intro v h
  change V+1 ≤ exp (splitBudget (log x)) at hv
  have hh := hV v (by linarith)
  have hx' := zero_le_one.trans hx
  refine ⟨(mul_le_mul_of_nonneg_left (le_abs_self _) hx').trans (hh.1 x hx (he v h)),?_⟩
  rw [← mul_neg]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hx').trans (hh.2 x hx (he v h))

/-- The rank choices, least multiple and both auxiliary logarithms
accompany the price of the exact signed sum on each integer. -/
theorem split_witness (P : Parameters) {c : ℝ} (hc : 275 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℕ in atTop,
      let W := exp (splitBudget (log x))
      ∃ D : Data P, D.natX = x ∧
        D.natX₁ = ⌊exp W⌋₊ ∧
        IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W ^ 6) < b} D.natB ∧
        IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} D.m ∧
        IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} D.r ∧
        D.logX₁ ∈ Set.Icc (W - 1) W ∧ D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
        (#D.aPlaces : ℝ) ≤ #D.bPlaces * W ^ 6 ∧
        D.x * primeRemainder P.d P.q₀ D.x ≤ c * splitPremium x * √(x:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  filter_upwards [ht.eventually (split_prime_scale P), ht.eventually_ge_atTop 100,
    (splitBudget_top.comp ht).eventually (wide_primes _ hf),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (split_secondary P),
    (splitBudget_top.comp ht).eventually (price_split P hc),
    eventually_ge_atTop (1:ℕ)] with x hq hy hwindow htail hquote hx
  obtain ⟨j,hj,hs⟩ := hq
  obtain ⟨D,hxD,_,hsec,hb,hm,hr,hv,hL,hcard⟩ :=
    hs.exists_split_data_fields (split_places hs hy) (hwindow j hj)
  have hdx : D.x = (x:ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have hsmall := htail D.logX₁ hv.1
  have hX : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  have ha := scaled_sixth D (hdx.symm ▸ hsmall.1) (hdx.symm ▸ hsmall.2)
  refine ⟨D,hxD,hsec,hb,hm,hr,hv,hL,hcard,ha.trans ?_⟩
  rw [hdx]
  exact hquote D.logB x hX (HasLogBound.pos D) hL.2

/-- One-sided estimate at every sufficiently large integer, for fixed parameters. -/
theorem split_integer (P : Parameters) {c : ℝ} (hc : 275 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder P.d P.q₀ n ≤
      c * splitPremium n * √(n:ℝ) := by
  filter_upwards [split_witness P hc] with n h
  obtain ⟨D,hd,_,_,_,_,_,_,_,h⟩ := h
  have hdn : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hd)
  rw [hdn] at h
  exact h

#print axioms split_premium_small
#print axioms split_secondary
#print axioms split_witness
#print axioms split_integer
end
end AegisOmega.Discrete.Lift
