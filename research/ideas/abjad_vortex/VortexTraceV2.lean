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

import VortexTraceV1

/-!
# The vortex reads the cubic characters of its own primes 2 and 3

Same table as `VortexTraceV1` (p = a² + 3b², a ≡ 1 mod 3, a_p = 2a, all split primes 7 ≤ p < 500).
Finite checks (not proofs of the classical laws behind them, which are cubic reciprocity):
* `two_cube`   : 2 is a cube mod p ↔ 3 ∣ b                      (Gauss);
* `three_cube` : 3 is a cube mod p ↔ 9 ∣ b·(a² − b²)            (Jacobi's law, in this normalisation).
Numerically (p ≤ 3·10⁶): "2 is a cube" is a function of (p mod 9, a_p mod 9), "3 is a cube" of
(p mod 81, a_p mod 81); for q = 5, 7, 11, 13 no tested modulus M makes "q is a cube" a function of
(p mod M, a_p mod M), although it is a function of (a, b) mod 3q.
-/

namespace CleanRH.VortexTraceV2
open CleanRH.VortexTraceV1

theorem two_cube : ∀ x ∈ tbl, (2 ^ ((x.1 - 1) / 3) % x.1 = 1 ↔ x.2.2 % 3 = 0) := gauss_table

theorem three_cube : ∀ x ∈ tbl,
    (3 ^ ((x.1 - 1) / 3) % x.1 = 1 ↔ ((x.2.2 : ℤ) * (x.2.1 ^ 2 - (x.2.2 : ℤ) ^ 2)) % 9 = 0) := by
  decide

end CleanRH.VortexTraceV2

#print axioms CleanRH.VortexTraceV2.two_cube
#print axioms CleanRH.VortexTraceV2.three_cube
