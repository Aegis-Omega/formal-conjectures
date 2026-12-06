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
import SnowflakeTrace

namespace Snowflake36a1

/-! Exact counts at small primes for the affine model. -/

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

theorem affineTrace_2 : affineTrace 2 = 0 := by decide
theorem affineTrace_3 : affineTrace 3 = 0 := by decide
theorem affineTrace_5 : affineTrace 5 = 0 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [affineTrace_eq_euler 5 (by decide)]
  decide
theorem affineTrace_7 : affineTrace 7 = -4 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [affineTrace_eq_euler 7 (by decide)]
  decide
theorem affineTrace_11 : affineTrace 11 = 0 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [affineTrace_eq_euler 11 (by decide)]
  decide
theorem affineTrace_13 : affineTrace 13 = 2 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  rw [affineTrace_eq_euler 13 (by decide)]
  decide
theorem affineTrace_17 : affineTrace 17 = 0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [affineTrace_eq_euler 17 (by decide)]
  decide
theorem affineTrace_19 : affineTrace 19 = 8 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [affineTrace_eq_euler 19 (by decide)]
  decide
theorem affineTrace_23 : affineTrace 23 = 0 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [affineTrace_eq_euler 23 (by decide)]
  decide
theorem affineTrace_29 : affineTrace 29 = 0 := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  rw [affineTrace_eq_euler 29 (by decide)]
  decide
theorem affineTrace_31 : affineTrace 31 = -4 := by
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  rw [affineTrace_eq_euler 31 (by decide)]
  decide
theorem affineTrace_37 : affineTrace 37 = -10 := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  rw [affineTrace_eq_euler 37 (by decide)]
  decide
theorem affineTrace_41 : affineTrace 41 = 0 := by
  let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
  rw [affineTrace_eq_euler 41 (by decide)]
  decide
theorem affineTrace_43 : affineTrace 43 = 8 := by
  let _ : Fact (Nat.Prime 43) := ⟨by decide⟩
  rw [affineTrace_eq_euler 43 (by decide)]
  decide
theorem affineTrace_47 : affineTrace 47 = 0 := by
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  rw [affineTrace_eq_euler 47 (by decide)]
  decide
theorem affineTrace_53 : affineTrace 53 = 0 := by
  let _ : Fact (Nat.Prime 53) := ⟨by decide⟩
  rw [affineTrace_eq_euler 53 (by decide)]
  decide
theorem affineTrace_59 : affineTrace 59 = 0 := by
  let _ : Fact (Nat.Prime 59) := ⟨by decide⟩
  rw [affineTrace_eq_euler 59 (by decide)]
  decide
theorem affineTrace_61 : affineTrace 61 = 14 := by
  let _ : Fact (Nat.Prime 61) := ⟨by decide⟩
  rw [affineTrace_eq_euler 61 (by decide)]
  decide
theorem affineTrace_67 : affineTrace 67 = -16 := by
  let _ : Fact (Nat.Prime 67) := ⟨by decide⟩
  rw [affineTrace_eq_euler 67 (by decide)]
  decide
theorem affineTrace_71 : affineTrace 71 = 0 := by
  let _ : Fact (Nat.Prime 71) := ⟨by decide⟩
  rw [affineTrace_eq_euler 71 (by decide)]
  decide
theorem affineTrace_73 : affineTrace 73 = -10 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  rw [affineTrace_eq_euler 73 (by decide)]
  decide
theorem affineTrace_79 : affineTrace 79 = -4 := by
  let _ : Fact (Nat.Prime 79) := ⟨by decide⟩
  rw [affineTrace_eq_euler 79 (by decide)]
  decide
theorem affineTrace_83 : affineTrace 83 = 0 := by
  let _ : Fact (Nat.Prime 83) := ⟨by decide⟩
  rw [affineTrace_eq_euler 83 (by decide)]
  decide
theorem affineTrace_89 : affineTrace 89 = 0 := by
  let _ : Fact (Nat.Prime 89) := ⟨by decide⟩
  rw [affineTrace_eq_euler 89 (by decide)]
  decide
theorem affineTrace_97 : affineTrace 97 = 14 := by
  let _ : Fact (Nat.Prime 97) := ⟨by decide⟩
  rw [affineTrace_eq_euler 97 (by decide)]
  decide
theorem affineTrace_103 : affineTrace 103 = 20 := by
  let _ : Fact (Nat.Prime 103) := ⟨by decide⟩
  rw [affineTrace_eq_euler 103 (by decide)]
  decide
theorem affineTrace_109 : affineTrace 109 = 2 := by
  let _ : Fact (Nat.Prime 109) := ⟨by decide⟩
  rw [affineTrace_eq_euler 109 (by decide)]
  decide
theorem affineTrace_127 : affineTrace 127 = 20 := by
  let _ : Fact (Nat.Prime 127) := ⟨by decide⟩
  rw [affineTrace_eq_euler 127 (by decide)]
  decide
theorem affineTrace_139 : affineTrace 139 = -16 := by
  let _ : Fact (Nat.Prime 139) := ⟨by decide⟩
  rw [affineTrace_eq_euler 139 (by decide)]
  decide
theorem affineTrace_151 : affineTrace 151 = -4 := by
  let _ : Fact (Nat.Prime 151) := ⟨by decide⟩
  rw [affineTrace_eq_euler 151 (by decide)]
  decide
theorem affineTrace_157 : affineTrace 157 = 14 := by
  let _ : Fact (Nat.Prime 157) := ⟨by decide⟩
  rw [affineTrace_eq_euler 157 (by decide)]
  decide
theorem affineTrace_163 : affineTrace 163 = 8 := by
  let _ : Fact (Nat.Prime 163) := ⟨by decide⟩
  rw [affineTrace_eq_euler 163 (by decide)]
  decide
theorem affineTrace_181 : affineTrace 181 = 26 := by
  let _ : Fact (Nat.Prime 181) := ⟨by decide⟩
  rw [affineTrace_eq_euler 181 (by decide)]
  decide
theorem affineTrace_193 : affineTrace 193 = 2 := by
  let _ : Fact (Nat.Prime 193) := ⟨by decide⟩
  rw [affineTrace_eq_euler 193 (by decide)]
  decide
theorem affineTrace_199 : affineTrace 199 = -28 := by
  let _ : Fact (Nat.Prime 199) := ⟨by decide⟩
  rw [affineTrace_eq_euler 199 (by decide)]
  decide

/-- The primes appearing in the trace table below 100 exhaust that range. -/
theorem trace_table_complete : ∀ p : Fin 100, p.val.Prime →
    p.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
      47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97] : List ℕ) := by decide

/-- At split primes below 200 the affine trace equals the trace of a primary
generator of norm p in the Eisenstein integers, written as a + b√−3. -/
theorem split_norm_trace_lt_200 (p : ℕ) [NeZero p] (hp : p.Prime)
    (hmod : p % 3 = 1) (hbound : p < 200) :
    ∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = p ∧ a % 3 = 1 ∧ affineTrace p = 2 * a := by
  have hcases : ∀ q : Fin 200, q.val.Prime → q.val % 3 = 1 →
    q.val = 7 ∨ q.val = 13 ∨ q.val = 19 ∨ q.val = 31 ∨ q.val = 37 ∨ q.val = 43 ∨ q.val = 61 ∨ q.val = 67 ∨ q.val = 73 ∨
    q.val = 79 ∨ q.val = 97 ∨ q.val = 103 ∨ q.val = 109 ∨ q.val = 127 ∨ q.val = 139 ∨ q.val = 151 ∨ q.val = 157 ∨ q.val = 163 ∨ q.val = 181 ∨ q.val = 193 ∨ q.val = 199 := by decide
  rcases hcases ⟨p, hbound⟩ hp hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨-2, 1, by decide, by decide, by simpa using affineTrace_7⟩
  · exact ⟨1, 2, by decide, by decide, by simpa using affineTrace_13⟩
  · exact ⟨4, 1, by decide, by decide, by simpa using affineTrace_19⟩
  · exact ⟨-2, 3, by decide, by decide, by simpa using affineTrace_31⟩
  · exact ⟨-5, 2, by decide, by decide, by simpa using affineTrace_37⟩
  · exact ⟨4, 3, by decide, by decide, by simpa using affineTrace_43⟩
  · exact ⟨7, 2, by decide, by decide, by simpa using affineTrace_61⟩
  · exact ⟨-8, 1, by decide, by decide, by simpa using affineTrace_67⟩
  · exact ⟨-5, 4, by decide, by decide, by simpa using affineTrace_73⟩
  · exact ⟨-2, 5, by decide, by decide, by simpa using affineTrace_79⟩
  · exact ⟨7, 4, by decide, by decide, by simpa using affineTrace_97⟩
  · exact ⟨10, 1, by decide, by decide, by simpa using affineTrace_103⟩
  · exact ⟨1, 6, by decide, by decide, by simpa using affineTrace_109⟩
  · exact ⟨10, 3, by decide, by decide, by simpa using affineTrace_127⟩
  · exact ⟨-8, 5, by decide, by decide, by simpa using affineTrace_139⟩
  · exact ⟨-2, 7, by decide, by decide, by simpa using affineTrace_151⟩
  · exact ⟨7, 6, by decide, by decide, by simpa using affineTrace_157⟩
  · exact ⟨4, 7, by decide, by decide, by simpa using affineTrace_163⟩
  · exact ⟨13, 2, by decide, by decide, by simpa using affineTrace_181⟩
  · exact ⟨1, 8, by decide, by decide, by simpa using affineTrace_193⟩
  · exact ⟨-14, 1, by decide, by decide, by simpa using affineTrace_199⟩

/-- Modulo 36 determines the splitting type but cannot determine the trace. -/
theorem same_mod36_different_trace :
    7 % 36 = 43 % 36 ∧ affineTrace 7 ≠ affineTrace 43 := by
  refine ⟨by decide, ?_⟩
  rw [affineTrace_7, affineTrace_43]
  decide

#print axioms affineTrace_2
#print axioms affineTrace_3
#print axioms affineTrace_5
#print axioms affineTrace_7
#print axioms affineTrace_11
#print axioms affineTrace_13
#print axioms affineTrace_17
#print axioms affineTrace_19
#print axioms affineTrace_23
#print axioms affineTrace_29
#print axioms affineTrace_31
#print axioms affineTrace_37
#print axioms affineTrace_41
#print axioms affineTrace_43
#print axioms affineTrace_47
#print axioms affineTrace_53
#print axioms affineTrace_59
#print axioms affineTrace_61
#print axioms affineTrace_67
#print axioms affineTrace_71
#print axioms affineTrace_73
#print axioms affineTrace_79
#print axioms affineTrace_83
#print axioms affineTrace_89
#print axioms affineTrace_97
#print axioms affineTrace_103
#print axioms affineTrace_109
#print axioms affineTrace_127
#print axioms affineTrace_139
#print axioms affineTrace_151
#print axioms affineTrace_157
#print axioms affineTrace_163
#print axioms affineTrace_181
#print axioms affineTrace_193
#print axioms affineTrace_199
#print axioms trace_table_complete
#print axioms split_norm_trace_lt_200
#print axioms same_mod36_different_trace

end Snowflake36a1
