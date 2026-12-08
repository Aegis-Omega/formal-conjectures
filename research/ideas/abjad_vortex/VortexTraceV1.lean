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
import Mathlib.Tactic

/-!
# Vortex positions of p and of the CM trace of y² = x³ + 1

For a split prime p (p ≡ 1 mod 3) of `E : y² = x³ + 1` (36a1) write p = a² + 3b², a ≡ 1 mod 3,
so that a_p = 2a. Proved here:
* `forbidden`: p ≢ a² + 6 (mod 9). So the vortex class of p forbids one vortex class of a = a_p/2.
* `split_iff`: p ≡ a² (mod 9) ↔ 3 ∣ b.
* `gauss_table`: for the split primes 7 ≤ p < 500 listed, 2^((p-1)/3) ≡ 1 (mod p) ↔ 3 ∣ b,
  i.e. the vortex test `p ≡ a² mod 9` decides whether 2 (the vortex generator) is a cube mod p.
  This is a finite check of Gauss's theorem p = x² + 27y² ↔ 2 is a cubic residue; not a proof of it.
-/

namespace CleanRH.VortexTraceV1

theorem forbidden_zmod : ∀ a b : ZMod 9, a ^ 2 + 3 * b ^ 2 ≠ a ^ 2 + 6 := by decide

theorem forbidden (a b : ℤ) : ((a ^ 2 + 3 * b ^ 2 : ℤ) : ZMod 9) ≠ (a : ZMod 9) ^ 2 + 6 := by
  push_cast; exact forbidden_zmod _ _

theorem split_iff_zmod : ∀ b : ZMod 9, (3 * b ^ 2 = 0 ↔ b.val % 3 = 0) := by decide

/-- (p, a, b) with p = a² + 3b², a ≡ 1 mod 3, for every split prime 7 ≤ p < 500. -/
def tbl : List (ℕ × ℤ × ℕ) := [(7, -2, 1), (13, 1, 2), (19, 4, 1), (31, -2, 3), (37, -5, 2), (43, 4, 3), (61, 7, 2), (67, -8, 1), (73, -5, 4), (79, -2, 5), (97, 7, 4), (103, 10, 1), (109, 1, 6), (127, 10, 3), (139, -8, 5), (151, -2, 7), (157, 7, 6), (163, 4, 7), (181, 13, 2), (193, 1, 8), (199, -14, 1), (211, -8, 7), (223, -14, 3), (229, -11, 6), (241, 7, 8), (271, -14, 5), (277, 13, 6), (283, 16, 3), (307, -8, 9), (313, -11, 8), (331, 16, 5), (337, -17, 4), (349, 7, 10), (367, -2, 11), (373, 19, 2), (379, 4, 11), (397, -17, 6), (409, 19, 4), (421, -11, 10), (433, 1, 12), (439, -14, 9), (457, -5, 12), (463, 10, 11), (487, 22, 1), (499, 16, 9)]

theorem tbl_repr : ∀ x ∈ tbl, (x.1 : ℤ) = x.2.1 ^ 2 + 3 * (x.2.2 : ℤ) ^ 2 ∧ x.2.1 % 3 = 1 := by decide

theorem gauss_table : ∀ x ∈ tbl, (2 ^ ((x.1 - 1) / 3) % x.1 = 1 ↔ x.2.2 % 3 = 0) := by decide

end CleanRH.VortexTraceV1

#print axioms CleanRH.VortexTraceV1.forbidden
#print axioms CleanRH.VortexTraceV1.split_iff_zmod
#print axioms CleanRH.VortexTraceV1.gauss_table
