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
import CvSNodeL138V1

/-!
Expose the actual four-prime-power sum at full width 13/8 without the
missing generated `CvSTauFast2L138V1` checker. The proof follows the
finite-sum reduction in `CvSTauPrimeL12V1.primeSum_eq`, using the Nov23 nodes.
-/

open Finset

namespace AEGIS.CvSPrimeSumL138V1

open AEGIS.CvSRowTailV1 AEGIS.RHKreinZetaBridgeV3
open AEGIS.CvSNodeL138V1

theorem primeSum_eq {M : ℕ} (hM : 5 ≤ M) (k : ℤ) :
    ∑ j ∈ range M, ppw j * Real.sin (2 * Real.pi * k * node (13 / 8) j / (13 / 8)) =
      ppw 1 * Real.sin (Real.pi * (16 * k * Real.log 2 / 13)) +
      ppw 2 * Real.sin (Real.pi * (16 * k * Real.log 3 / 13)) +
      ppw 3 * Real.sin (Real.pi * (32 * k * Real.log 2 / 13)) +
      ppw 4 * Real.sin (Real.pi * (16 * k * Real.log 5 / 13)) := by
  have hz : ∀ j ∈ range M, j ∉ range 5 →
      ppw j * Real.sin (2 * Real.pi * k * node (13 / 8) j / (13 / 8)) = 0 := by
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [node_big hj, show 2 * Real.pi * k * (13 / 8) / (13 / 8) =
      ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring, Real.sin_int_mul_pi, mul_zero]
  rw [← sum_subset (range_mono hM) hz]
  simp only [sum_range_succ, sum_range_zero, node_zero, node_one, node_two,
    node_three, node_four]
  rw [show 2 * Real.pi * k * Real.log 2 / (13 / 8) =
      Real.pi * (16 * k * Real.log 2 / 13) by ring,
    show 2 * Real.pi * k * Real.log 3 / (13 / 8) =
      Real.pi * (16 * k * Real.log 3 / 13) by ring,
    show 2 * Real.pi * k * (2 * Real.log 2) / (13 / 8) =
      Real.pi * (32 * k * Real.log 2 / 13) by ring,
    show 2 * Real.pi * k * Real.log 5 / (13 / 8) =
      Real.pi * (16 * k * Real.log 5 / 13) by ring]
  simp

end AEGIS.CvSPrimeSumL138V1

#print axioms AEGIS.CvSPrimeSumL138V1.primeSum_eq
