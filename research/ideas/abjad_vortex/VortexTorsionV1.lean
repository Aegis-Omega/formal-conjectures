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

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic

/-!
# The vortex law is the 3-torsion of the snowflake curve y² = x³ + 1

Algebraic core (any field F with 2 ≠ 0, 3 ≠ 0):
* `tripling_x`: for a point (x, y) on y² = x³ + 1 with y ≠ 0, the doubling x-coordinate
  s² − 2x (slope s = 3x²/(2y)) equals x  ↔  x·(x³ + 4) = 0.  (2P = −P, i.e. 3P = O, ↔ ψ₃(x) = 3x(x³+4) = 0.)
* `cube_neg_four_iff`: −4 is a cube in F ↔ 2 is a cube in F.
So the non-trivial 3-torsion x-coordinates are the cube roots of −4, and they exist exactly when 2 is a cube
(their y² = −3). With `VortexTraceV1` (finite check p < 500, Gauss in general):
full 3-torsion of E(F_p) ↔ 2 is a cube mod p ↔ p ≡ (a_p/2)² (mod 9).
Brute-force check of "E(F_p)[m] ≅ (Z/m)² ↔ m ∣ 2b ∧ m ∣ a+b−1" for m ∣ 36, p < 2500: scripts/bias/torsion.py.
-/

namespace CleanRH.VortexTorsionV1

variable {F : Type*} [Field F]

theorem tripling_x (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {x y : F}
    (hE : y ^ 2 = x ^ 3 + 1) (hy : y ≠ 0) :
    (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x ↔ x * (x ^ 3 + 4) = 0 := by
  have h4n : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h4 : (4 : F) * y ^ 2 ≠ 0 := mul_ne_zero h4n (pow_ne_zero 2 hy)
  have key : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x - x = -(3 * x * (x ^ 3 + 4)) / (4 * y ^ 2) := by
    rw [eq_div_iff h4, div_pow]
    field_simp
    rw [hE]; ring
  constructor
  · intro h
    have h0 : -(3 * x * (x ^ 3 + 4)) / (4 * y ^ 2) = 0 := by rw [← key, h]; ring
    rw [div_eq_zero_iff, neg_eq_zero] at h0
    have h0' := h0.resolve_right h4
    have h3x : (3 : F) * (x * (x ^ 3 + 4)) = 0 := by rw [← h0']; ring
    exact (mul_eq_zero.1 h3x).resolve_left h3
  · intro h
    have : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x - x = 0 := by
      rw [key]; have : 3 * x * (x ^ 3 + 4) = 3 * (x * (x ^ 3 + 4)) := by ring
      rw [this, h]; simp
    linear_combination this

theorem cube_neg_four_iff (h2 : (2 : F) ≠ 0) :
    (∃ x : F, x ^ 3 = -4) ↔ ∃ y : F, y ^ 3 = 2 := by
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply h4; have := hx.symm; simp at this; exact this
    refine ⟨-2 / x, ?_⟩
    rw [div_pow, hx]
    have : (-2 : F) ^ 3 = -8 := by norm_num
    rw [this]; field_simp; norm_num
  · rintro ⟨y, hy⟩
    refine ⟨-y ^ 2, ?_⟩
    have : (-y ^ 2) ^ 3 = -(y ^ 3) ^ 2 := by ring
    rw [this, hy]; norm_num

end CleanRH.VortexTorsionV1

#print axioms CleanRH.VortexTorsionV1.tripling_x
#print axioms CleanRH.VortexTorsionV1.cube_neg_four_iff
