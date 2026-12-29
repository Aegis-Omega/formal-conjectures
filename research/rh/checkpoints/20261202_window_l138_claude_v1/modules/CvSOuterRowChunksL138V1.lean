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
import Mathlib

/-! Data for `CvSOuterRowSumL138V1`: `U d = ⌈2^40/d²⌉`, the 721-distance windows, and 19 `decide +kernel`
checks of 60 windows each. Not RH. -/

open Finset

namespace AEGIS.CvSOuterRowChunksL138V1

/-- `⌈2^40 / d²⌉`. -/
def U (d : ℕ) : ℕ := (2 ^ 40 + d * d - 1) / (d * d)

/-- The window of distances `m − 360, …, m + 360`. -/
def win (m : ℕ) : ℕ := ∑ j ∈ range 721, U (m - 360 + j)

/-- The windows `361 + 60k, …, 361 + 60k + 59`. -/
def chunkSum (k : ℕ) : ℕ := ∑ i ∈ range 60, win (361 + (60 * k + i))

set_option maxRecDepth 100000 in
theorem chunk0 : chunkSum 0 = 6148081338813 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk1 : chunkSum 1 = 680722326466 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk2 : chunkSum 2 = 370038802087 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk3 : chunkSum 3 = 245423999710 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk4 : chunkSum 4 = 178758216448 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk5 : chunkSum 5 = 137677879790 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk6 : chunkSum 6 = 110096302234 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk7 : chunkSum 7 = 90469834457 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk8 : chunkSum 8 = 75902004027 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk9 : chunkSum 9 = 64735414719 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk10 : chunkSum 10 = 55955591542 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk11 : chunkSum 11 = 48908395416 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk12 : chunkSum 12 = 43154149668 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk13 : chunkSum 13 = 38387124273 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk14 : chunkSum 14 = 34388629653 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk15 : chunkSum 15 = 30998441397 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk16 : chunkSum 16 = 28096728905 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk17 : chunkSum 17 = 25592255299 := by decide +kernel

set_option maxRecDepth 100000 in
theorem chunk18 : chunkSum 18 = 23414455466 := by decide +kernel

end AEGIS.CvSOuterRowChunksL138V1
