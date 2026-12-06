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

theorem law_19 : ∀ j : Fin 10,
    TwistResidueLaw 19 (twists j) (sexticTraceNat 19 (twists j)) := by
  decide

theorem law_67 : ∀ j : Fin 10,
    TwistResidueLaw 67 (twists j) (sexticTraceNat 67 (twists j)) := by
  decide

theorem law_109 : ∀ j : Fin 10,
    TwistResidueLaw 109 (twists j) (sexticTraceNat 109 (twists j)) := by
  decide

theorem law_163 : ∀ j : Fin 10,
    TwistResidueLaw 163 (twists j) (sexticTraceNat 163 (twists j)) := by
  decide

theorem law_223 : ∀ j : Fin 10,
    TwistResidueLaw 223 (twists j) (sexticTraceNat 223 (twists j)) := by
  decide

theorem law_283 : ∀ j : Fin 10,
    TwistResidueLaw 283 (twists j) (sexticTraceNat 283 (twists j)) := by
  decide

theorem law_349 : ∀ j : Fin 10,
    TwistResidueLaw 349 (twists j) (sexticTraceNat 349 (twists j)) := by
  decide

theorem law_409 : ∀ j : Fin 10,
    TwistResidueLaw 409 (twists j) (sexticTraceNat 409 (twists j)) := by
  decide

theorem law_463 : ∀ j : Fin 10,
    TwistResidueLaw 463 (twists j) (sexticTraceNat 463 (twists j)) := by
  decide

#print axioms law_19
#print axioms law_67
#print axioms law_109
#print axioms law_163
#print axioms law_223
#print axioms law_283
#print axioms law_349
#print axioms law_409
#print axioms law_463

end Snowflake36a1
