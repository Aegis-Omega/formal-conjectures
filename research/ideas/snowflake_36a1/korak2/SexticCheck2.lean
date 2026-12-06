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

theorem law_13 : ∀ j : Fin 10,
    TwistResidueLaw 13 (twists j) (sexticTraceNat 13 (twists j)) := by
  decide

theorem law_61 : ∀ j : Fin 10,
    TwistResidueLaw 61 (twists j) (sexticTraceNat 61 (twists j)) := by
  decide

theorem law_103 : ∀ j : Fin 10,
    TwistResidueLaw 103 (twists j) (sexticTraceNat 103 (twists j)) := by
  decide

theorem law_157 : ∀ j : Fin 10,
    TwistResidueLaw 157 (twists j) (sexticTraceNat 157 (twists j)) := by
  decide

theorem law_211 : ∀ j : Fin 10,
    TwistResidueLaw 211 (twists j) (sexticTraceNat 211 (twists j)) := by
  decide

theorem law_277 : ∀ j : Fin 10,
    TwistResidueLaw 277 (twists j) (sexticTraceNat 277 (twists j)) := by
  decide

theorem law_337 : ∀ j : Fin 10,
    TwistResidueLaw 337 (twists j) (sexticTraceNat 337 (twists j)) := by
  decide

theorem law_397 : ∀ j : Fin 10,
    TwistResidueLaw 397 (twists j) (sexticTraceNat 397 (twists j)) := by
  decide

theorem law_457 : ∀ j : Fin 10,
    TwistResidueLaw 457 (twists j) (sexticTraceNat 457 (twists j)) := by
  decide

#print axioms law_13
#print axioms law_61
#print axioms law_103
#print axioms law_157
#print axioms law_211
#print axioms law_277
#print axioms law_337
#print axioms law_397
#print axioms law_457

end Snowflake36a1
