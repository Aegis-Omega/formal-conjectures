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

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Rodin's vortex figure as the character group of `(ZMod 9)ˣ`

* `vortex_cycle`: the vortex cycle 1 → 2 → 4 → 8 → 7 → 5 is the powers of 2 mod 9.
* `triads_are_squares`: Rodin's triad {1,4,7} is exactly the set of squares of vortex numbers.
* `mirror_iff_sq`: mirror pairs (a, 9 − a) are exactly the fibres of squaring: a² = b² ↔ b = ±a.
* `triad_iff_cube`: triads are exactly the fibres of cubing: a³ = b³ ↔ a ≡ b (mod 3).
* `cubes_on_axis`: every vortex cube lies on the mirror axis {1, 8}.
* `prime_cube_on_axis`: for every prime p ≠ 3, p³ ≡ 1 or 8 (mod 9).
  This is the source of the lag of the {1,8} pair in the prime race (REZULTATI §10).
-/

namespace CleanRH.VortexRodinV1

/-- The six vortex numbers. -/
def vortex : Finset (ZMod 9) := {1, 2, 4, 8, 7, 5}

theorem vortex_cycle :
    (List.range 6).map (fun k => (2 : ZMod 9) ^ k) = [1, 2, 4, 8, 7, 5] := by decide

theorem vortex_eq_units : ∀ a : ZMod 9, a ∈ vortex ↔ IsUnit a := by
  intro a
  rw [isUnit_iff_exists_inv]
  revert a; decide

theorem triads_are_squares :
    ∀ a : ZMod 9, (∃ c ∈ vortex, c ^ 2 = a) ↔ a ∈ ({1, 4, 7} : Finset (ZMod 9)) := by decide

theorem mirror_iff_sq : ∀ a ∈ vortex, ∀ b ∈ vortex, a ^ 2 = b ^ 2 ↔ (b = a ∨ b = -a) := by
  decide

theorem triad_iff_cube :
    ∀ a ∈ vortex, ∀ b ∈ vortex, a ^ 3 = b ^ 3 ↔ a.val % 3 = b.val % 3 := by decide

theorem cubes_on_axis : ∀ a ∈ vortex, a ^ 3 = 1 ∨ a ^ 3 = 8 := by decide

theorem prime_cube_on_axis {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) :
    (p : ZMod 9) ^ 3 = 1 ∨ (p : ZMod 9) ^ 3 = 8 := by
  have hn : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  have hr : ¬ 3 ∣ p % 9 := fun h => hn (by
    have := Nat.div_add_mod p 9
    omega)
  have key : ∀ r : ℕ, r < 9 → ¬ 3 ∣ r → ((r : ZMod 9)) ^ 3 = 1 ∨ ((r : ZMod 9)) ^ 3 = 8 := by decide
  rw [← ZMod.natCast_mod p 9]
  exact key _ (Nat.mod_lt _ (by decide)) hr

end CleanRH.VortexRodinV1

#print axioms CleanRH.VortexRodinV1.vortex_eq_units
#print axioms CleanRH.VortexRodinV1.mirror_iff_sq
#print axioms CleanRH.VortexRodinV1.triad_iff_cube
#print axioms CleanRH.VortexRodinV1.prime_cube_on_axis
