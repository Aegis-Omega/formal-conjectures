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

import New.Spanning.Unfolding.FillingAdmissible

namespace New.Data
open Real
variable {P : Parameters} (D : Data P)

/-- `N_le_pow` for any positive natural `p` in place of `N`, using only the upper end
`log p ≤ 30 m log b`. No lower bound on `p`, no `log_N_mem`. -/
theorem le_pow_of_log_le {p : ℕ} (hp : 0 < p) (h : Real.log p ≤ 30 * D.m * D.logB) :
    (p : ℝ) ≤ D.b ^ (60 * D.shape.n) := by
  have h_log : Real.log p ≤ 30 * (2 * D.ϱ + 2) * D.logB := by
    simpa [D.m_eq_two_mul_varrho_add_two] using h
  rw [← log_le_log_iff (Nat.cast_pos.2 hp) (by positivity), log_pow, log_exp]
  push_cast
  linarith

/-- The original is the special case `p = N`. -/
example : (D.N : ℝ) ≤ D.b ^ (60 * D.shape.n) :=
  D.le_pow_of_log_le D.N_prime.pos D.log_N_mem_Icc.2

/-- Monotone form: any `p ≤ N` also satisfies the bound. -/
theorem le_pow_of_le_N {p : ℕ} (hpN : p ≤ D.N) :
    (p : ℝ) ≤ D.b ^ (60 * D.shape.n) :=
  (Nat.cast_le.2 hpN).trans D.N_le_pow

end New.Data
#print axioms New.Data.le_pow_of_log_le
#print axioms New.Data.le_pow_of_le_N
