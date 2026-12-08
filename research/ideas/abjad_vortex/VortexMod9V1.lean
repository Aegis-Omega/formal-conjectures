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

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Vortex (Abjad) mod 9 and mod 36, in their own terms

The user's Abjad/vortex idea (Gate 215, May 2026; v0.1 freeze, Aug 2026; D36, Sep 2026):
the doubling map `x ↦ 2x mod 9` has orbits `{0}`, `{3,6}`, `{1,2,4,8,7,5}`;
mod 36, `D = x ↦ 2x` has the Fitting splitting `P = D⁶ = 28x`, `Q = 9x`.

Proved here:
* `vortex_cycle`: the hexadic cycle is exactly the powers of 2 mod 9, period 6;
* `hexadic_iff_unit`: hexadic classes = units of `ZMod 9` (so 2 is a primitive root);
* `triadic_prime`: the only prime in a triadic class is 3;
* `parity_mod3`: even cycle positions are ≡ 1 mod 3, odd positions ≡ 2 mod 3;
* `vortex_primes_infinite`: every cycle position holds infinitely many primes
  (Mathlib's Dirichlet theorem);
* D36 facts and `units36_exponent`: (ZMod 36)ˣ has exponent 6 (not cyclic).
-/

namespace CleanRH.VortexMod9V1

/-- The hexadic vortex cycle `1 → 2 → 4 → 8 → 7 → 5`. -/
def cycle : List (ZMod 9) := [1, 2, 4, 8, 7, 5]

theorem vortex_cycle : ∀ j : Fin 6, (2 : ZMod 9) ^ (j : ℕ) = cycle.get ⟨j, by simp [cycle]⟩ := by
  decide

theorem two_pow_six : (2 : ZMod 9) ^ 6 = 1 ∧ ∀ j : ℕ, 0 < j → j < 6 → (2 : ZMod 9) ^ j ≠ 1 := by
  refine ⟨by decide, fun j h0 h6 => ?_⟩
  interval_cases j <;> decide

theorem hexadic_iff_unit (a : ZMod 9) : IsUnit a ↔ a ∈ cycle := by
  have h : ∀ b : ZMod 9, (b.val.Coprime 9 ↔ b ∈ cycle) := by decide
  rw [← h, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]

theorem triadic_prime {p : ℕ} (hp : p.Prime) (h : p % 3 = 0) : p = 3 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm

theorem parity_mod3 : ∀ j : Fin 6, ((2 : ZMod 9) ^ (j : ℕ)).val % 3 = if (j : ℕ) % 2 = 0 then 1 else 2 := by
  decide

theorem isUnit_two : IsUnit (2 : ZMod 9) := IsUnit.of_mul_eq_one (b := 5) (by decide)

theorem vortex_primes_infinite (j : ℕ) :
    {p : ℕ | p.Prime ∧ (p : ZMod 9) = 2 ^ j}.Infinite :=
  Nat.infinite_setOfPred_prime_and_eq_mod (isUnit_two.pow j)

/-! ### D36 -/

theorem d36_P_idem : (28 : ZMod 36) * 28 = 28 := by decide
theorem d36_Q_idem : (9 : ZMod 36) * 9 = 9 := by decide
theorem d36_split : (28 : ZMod 36) + 9 = 1 ∧ (28 : ZMod 36) * 9 = 0 := by decide
theorem d36_P_eq : (2 : ZMod 36) ^ 6 = 28 := by decide
theorem d36_D3 : (2 : ZMod 36) ^ 3 = -28 := by decide
theorem d36_eventual_period : (2 : ZMod 36) ^ 8 = 2 ^ 2 ∧ (2 : ZMod 36) ^ 7 ≠ 2 ^ 1 := by decide

theorem units36_exponent : ∀ a : ZMod 36, a.val.Coprime 36 → a ^ 6 = 1 := by decide
/-- 12 units mod 36 but every unit has order dividing 6: (ZMod 36)ˣ ≅ C2 × C6 is not cyclic. -/
theorem units36_card : ((Finset.univ : Finset (ZMod 36)).filter (fun a => a.val.Coprime 36)).card = 12 := by
  decide

end CleanRH.VortexMod9V1

#print axioms CleanRH.VortexMod9V1.hexadic_iff_unit
#print axioms CleanRH.VortexMod9V1.vortex_primes_infinite
#print axioms CleanRH.VortexMod9V1.units36_exponent
