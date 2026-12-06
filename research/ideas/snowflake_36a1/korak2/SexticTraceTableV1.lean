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
import SexticCheck1
import SexticCheck2
import SexticCheck3
import SexticCheck4
import SexticCheck5

namespace Snowflake36a1

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

/-- All ten requested twists at every split prime below 500. -/
theorem sexticTrace_law_lt_500 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hb : p < 500)
    (hs : p % 3 = 1) : ∀ j : Fin 10, TwistResidueLaw p (twists j) (sexticTrace p (twists j)) := by
  apply all_twists_of_check p hp (by omega)
  have covers : ∀ q : Fin 500, q.val.Prime → 5 ≤ q.val → q.val % 3 = 1 →
    q.val = 7 ∨ q.val = 13 ∨ q.val = 19 ∨ q.val = 31 ∨ q.val = 37 ∨ q.val = 43 ∨ q.val = 61 ∨
    q.val = 67 ∨ q.val = 73 ∨ q.val = 79 ∨ q.val = 97 ∨ q.val = 103 ∨ q.val = 109 ∨ q.val = 127 ∨
    q.val = 139 ∨ q.val = 151 ∨ q.val = 157 ∨ q.val = 163 ∨ q.val = 181 ∨ q.val = 193 ∨ q.val = 199 ∨
    q.val = 211 ∨ q.val = 223 ∨ q.val = 229 ∨ q.val = 241 ∨ q.val = 271 ∨ q.val = 277 ∨ q.val = 283 ∨
    q.val = 307 ∨ q.val = 313 ∨ q.val = 331 ∨ q.val = 337 ∨ q.val = 349 ∨ q.val = 367 ∨ q.val = 373 ∨
    q.val = 379 ∨ q.val = 397 ∨ q.val = 409 ∨ q.val = 421 ∨ q.val = 433 ∨ q.val = 439 ∨ q.val = 457 ∨
    q.val = 463 ∨ q.val = 487 ∨ q.val = 499 := by decide
  rcases covers ⟨p, hb⟩ Fact.out hp hs with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact law_7
  · exact law_13
  · exact law_19
  · exact law_31
  · exact law_37
  · exact law_43
  · exact law_61
  · exact law_67
  · exact law_73
  · exact law_79
  · exact law_97
  · exact law_103
  · exact law_109
  · exact law_127
  · exact law_139
  · exact law_151
  · exact law_157
  · exact law_163
  · exact law_181
  · exact law_193
  · exact law_199
  · exact law_211
  · exact law_223
  · exact law_229
  · exact law_241
  · exact law_271
  · exact law_277
  · exact law_283
  · exact law_307
  · exact law_313
  · exact law_331
  · exact law_337
  · exact law_349
  · exact law_367
  · exact law_373
  · exact law_379
  · exact law_397
  · exact law_409
  · exact law_421
  · exact law_433
  · exact law_439
  · exact law_457
  · exact law_463
  · exact law_487
  · exact law_499

#print axioms sexticTrace_law_lt_500

end Snowflake36a1
