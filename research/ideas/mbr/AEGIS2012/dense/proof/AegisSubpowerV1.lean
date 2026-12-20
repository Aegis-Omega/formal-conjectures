import AegisSixthSamplesV1
import AegisSubpowerPlaceV1
import AegisQuantitativeV1

/-!
# Keeping the same principal cut while eliminating a fixed power from the place loss

The cost here is attached to actual data, including the lower bound on log x₁.
A variable dimension is used only to choose the sparse set of places.
All prime-window estimates are invoked with their original fixed parameters.
-/
noncomputable section
namespace AegisOmega.Discrete.Lift
open Finset Real Filter New New.Data

theorem strict_saving {P : Parameters} (D : Data P) :
    275 * (D.f * D.a * (D.logB * Real.exp (Real.log D.logB / 6))) <
      995 * (D.f * D.a * D.logB ^ 2) := by
  have hf : (0:ℝ) < D.f := HasLogBound.pos D
  have ha : (0:ℝ) < D.a := HasLogBound.pos D
  have hl : 1 ≤ D.logB := D.le_of_hasLogBound
  have hL := zero_lt_one.trans_le hl
  have hz : Real.exp (Real.log D.logB / 6) ≤ D.logB :=
    (Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hl] :
      Real.log D.logB / 6 ≤ Real.log D.logB)).trans_eq (Real.exp_log hL)
  calc
    _ ≤ 275 * (D.f * D.a * (D.logB * D.logB)) := by gcongr
    _ < _ := by rw [← sq]; gcongr; norm_num

/-- A single tuple satisfies the two cuts, the thin loss, the place comparison,
and a signed prime remainder bound with an explicit non-power factor. -/
theorem subpower_sample (P : Parameters) {ε c : ℝ} (he : 0 < ε) (he' : ε < 1 / 100)
    (hc : 275 * (P.q₀.totient : ℝ) < c) :
    ∀ᶠ n : ℕ in atTop, ∃ D : Data P, D.natX = n ∧
      (n : ℝ) ^ (ε/6) - 1 ≤ D.logX₁ ∧ D.logB ∈ Set.Icc ((n : ℝ)^ε) ((n : ℝ)^ε + 1) ∧
      (#D.aPlaces : ℝ) ≤ #D.bPlaces * P.placeLoss n ∧
      (D.m : ℝ) * D.totalRemainder ≤ 275*(D.f * D.a * (D.logB * exp (log D.logB / 6))) ∧
      (n : ℝ)*primeRemainder P.d P.q₀ n ≤
        c * P.placeLoss n * (n : ℝ)^((1:ℝ)/2 + (7/6)*ε) := by
  let _ : Fact P.d.Prime := ⟨P.d_prime⟩
  have hcop : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right (towerDeg 0)) (P.coprime_q₁_d 0)
  have hsec := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (secondary (by have := P.sixty_four_lt_d; omega : P.d ≠ 2) hcop he)
  obtain ⟨ρ,hρ,hc'⟩ := coefficient_room (Nat.cast_nonneg _) hc
  have hbig : ∀ᶠ n : ℕ in atTop, 2 ≤ ρ * (n : ℝ)^ε := by
    filter_upwards [((tendsto_rpow_atTop he).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2/ρ)] with n hn
    exact (div_le_iff₀' hρ).mp hn
  filter_upwards [eventually_exists_subpower_data P he he',hsec,hbig,eventually_ge_atTop (1:ℕ)]
    with n h hs hg hn
  obtain ⟨D,hx,hy,hl,hcard⟩ := h
  have hxx : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hx)
  have ht : 1 ≤ P.placeLoss n := Real.one_le_exp (by positivity)
  obtain ⟨hU,hV⟩ := hs _ hy
  have hh := scaled_dense D (zero_le_one.trans ht) hcard (hxx.symm ▸ hU) (hxx.symm ▸ hV)
  rw [hxx] at hh
  refine ⟨D,hx,hy,hl,hcard,sixth_cost D,hh.trans ?_⟩
  have hX : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (quantitative_scale (Nat.cast_nonneg _) hX (HasLogBound.pos D) ht he hρ hl.2 hg).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans ht)) (by positivity)

theorem subpower_prime_bound (P : Parameters) {ε c : ℝ}
    (he : 0 < ε) (he' : ε < 1 / 100) (hc : 275*(P.q₀.totient : ℝ) < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)*primeRemainder P.d P.q₀ n ≤
      c * P.placeLoss n * (n : ℝ)^((1:ℝ)/2 + (7/6)*ε) := by
  filter_upwards [subpower_sample P he he' hc] with n hn
  obtain ⟨_,_,_,_,_,_,hr⟩ := hn
  exact hr

#print axioms strict_saving
#print axioms subpower_sample
#print axioms subpower_prime_bound
end AegisOmega.Discrete.Lift
end
