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
import SexticTraceV1

namespace Snowflake36a1

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem law_37 : ∀ j : Fin 10,
    TwistResidueLaw 37 (twists j) (sexticTraceNat 37 (twists j)) := by
  decide

theorem law_79 : ∀ j : Fin 10,
    TwistResidueLaw 79 (twists j) (sexticTraceNat 79 (twists j)) := by
  decide

theorem law_139 : ∀ j : Fin 10,
    TwistResidueLaw 139 (twists j) (sexticTraceNat 139 (twists j)) := by
  decide

theorem law_193 : ∀ j : Fin 10,
    TwistResidueLaw 193 (twists j) (sexticTraceNat 193 (twists j)) := by
  decide

theorem law_241 : ∀ j : Fin 10,
    TwistResidueLaw 241 (twists j) (sexticTraceNat 241 (twists j)) := by
  decide

theorem law_313 : ∀ j : Fin 10,
    TwistResidueLaw 313 (twists j) (sexticTraceNat 313 (twists j)) := by
  decide

theorem law_373 : ∀ j : Fin 10,
    TwistResidueLaw 373 (twists j) (sexticTraceNat 373 (twists j)) := by
  decide

theorem law_433 : ∀ j : Fin 10,
    TwistResidueLaw 433 (twists j) (sexticTraceNat 433 (twists j)) := by
  decide

theorem law_499 : ∀ j : Fin 10,
    TwistResidueLaw 499 (twists j) (sexticTraceNat 499 (twists j)) := by
  decide

#print axioms law_37
#print axioms law_79
#print axioms law_139
#print axioms law_193
#print axioms law_241
#print axioms law_313
#print axioms law_373
#print axioms law_433
#print axioms law_499

end Snowflake36a1
