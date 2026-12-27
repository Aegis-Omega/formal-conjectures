/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- AEGIS Q20, local arithmetic extension over 08fddd4a. Geometric inputs
via the formalization by Anthropic PBC of Alpöge et al., 72fead10. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisRadixFibreV1
public import FormalConjecturesUtil.AegisQ20.AegisFixedRealV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! Supply both input fields for the original two-scale construction.
The cut, primes, tail and polynomial exponent are the ones in Fixed. -/
namespace AegisOmega.Radix
open Real Filter New NumberField AegisOmega.Discrete.Lift AegisOmega.FibreFee
noncomputable section
variable {C : ℝ}

theorem all_places (P : Parameters) (hc : edge < C) :
    ∀ᶠ y : ℝ in atTop, P.SparseScale y (exp (budget C y)) := by
  filter_upwards [room hc,fibre_cut_fits,
    shorter_top.eventually (splitBudget_small (by norm_num : (0:ℝ)<1))] with y hr hf hs
  refine sparse hr (hf.1.trans hf.2) ?_
  change splitBudget (shorter y) ≤ 1 * shorter y at hs
  unfold fibreBudget
  unfold shorter at hs ⊢
  linarith only [hr.large,hs]

lemma poly_room (hc : edge < C) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, (C*y)^k ≤ exp (budget C y) := by
  let a := 3*(k:ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [room hc,tax_small hc (show 0 < 20/a^2 by positivity)] with y hr h
  have hp : 0 < tax C y := zero_lt_one.trans_le hr.log_min
  have hle : a*tax C y ≤ width C y := by
    have he := (le_div_iff₀ (sq_pos_of_pos ha)).mp
      (h.trans_eq (div_mul_eq_mul_div _ _ _))
    apply Real.le_sqrt_of_sq_le
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he hp.le)
  have hd : 0 < C*y := by linarith only [hr.D,hr.large]
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  change k * tax C y ≤ _
  unfold a at hle
  unfold budget
  linarith only [hle,hp]

lemma cut_room (hc : edge < C) :
    ∀ᶠ y : ℝ in atTop, 2e6*y ≤ cut 11 y ∧ cut 11 y ≤ exp (budget C y) := by
  filter_upwards [room hc,poly_room hc 12, fits (by decide : 2 ≤ 11) (by decide)]
    with y hr hb hf
  have hy : 1 ≤ 3*y := by linarith only [hr.large]
  have hd : 2 ≤ C*y := by linarith only [hr.D,hr.large]
  have hz : 3*y ≤ C*y := by linarith only [hr.D,hr.large]
  refine ⟨hf.1,le_trans ?_ hb⟩
  unfold cut
  have hp := pow_le_pow_left₀ (zero_le_one.trans hy) hz 11
  have h₁ := one_le_pow₀ hy (n := 11)
  rw [pow_succ (C*y) 11]
  linarith only [h₁, hp, mul_le_mul_of_nonneg_left hd (zero_le_one.trans (h₁.trans hp))]

theorem prime_scale (P : Parameters) (hc : edge < C) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, (n:ℝ) ≤ 2*budget C y ∧
      P.PrimeScale n y (exp (budget C y)) := by
  let a := 99 * (P.q₀:ℝ) * P.d
  filter_upwards [room hc, (tax_top hc).eventually_ge_atTop a,
    (budget_top hc).eventually_ge_atTop 2,
    (budget_top hc).eventually_ge_atTop (1e12 * P.constantBound),
    (Real.tendsto_exp_atTop.comp (budget_top hc)).eventually_ge_atTop
      (2 * classNumber P.K + 2),cut_room hc] with y hr he hw hconst hclass hf
  let n := ⌈budget C y⌉₊
  have h₀ : 0 < budget C y := by linarith only [hw]
  have hbound : (n:ℝ) ≤ 2*budget C y := by
    have hh : (n:ℝ) < budget C y + 1 := Nat.ceil_lt_add_one h₀.le
    linarith only [hh,hw]
  have hlarge := hf.1.trans hf.2
  refine ⟨n,hbound,?_⟩
  constructor
  · rw [log_exp]
    linarith only [hr.small,hr.large]
  · rwa [log_exp]
  · exact hlarge
  · exact hclass
  · exact Nat.ceil_pos.mpr h₀
  · linarith only [hbound,hr.small,hr.large,hlarge]
  · rw [log_exp]
    have hside : a*y ≤ (width C y / 3)^2 := by
      rw [div_pow,hr.width_sq]
      have hy : 0 ≤ y := by linarith only [hr.large]
      linarith only [mul_le_mul_of_nonneg_right he hy,
        mul_nonneg hy (zero_le_one.trans hr.log_min)]
    have hwle : width C y / 3 ≤ budget C y := by
      unfold budget
      linarith only [hr.log_min]
    exact hside.trans ((pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hwle 2).trans
      ((sq _).trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil (budget C y)) h₀.le)))

#print axioms all_places
#print axioms cut_room
#print axioms prime_scale
end
end AegisOmega.Radix
