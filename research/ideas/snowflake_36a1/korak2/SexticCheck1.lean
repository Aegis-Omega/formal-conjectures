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

theorem law_7 : ∀ j : Fin 10,
    TwistResidueLaw 7 (twists j) (sexticTraceNat 7 (twists j)) := by
  decide

theorem law_43 : ∀ j : Fin 10,
    TwistResidueLaw 43 (twists j) (sexticTraceNat 43 (twists j)) := by
  decide

theorem law_97 : ∀ j : Fin 10,
    TwistResidueLaw 97 (twists j) (sexticTraceNat 97 (twists j)) := by
  decide

theorem law_151 : ∀ j : Fin 10,
    TwistResidueLaw 151 (twists j) (sexticTraceNat 151 (twists j)) := by
  decide

theorem law_199 : ∀ j : Fin 10,
    TwistResidueLaw 199 (twists j) (sexticTraceNat 199 (twists j)) := by
  decide

theorem law_271 : ∀ j : Fin 10,
    TwistResidueLaw 271 (twists j) (sexticTraceNat 271 (twists j)) := by
  decide

theorem law_331 : ∀ j : Fin 10,
    TwistResidueLaw 331 (twists j) (sexticTraceNat 331 (twists j)) := by
  decide

theorem law_379 : ∀ j : Fin 10,
    TwistResidueLaw 379 (twists j) (sexticTraceNat 379 (twists j)) := by
  decide

theorem law_439 : ∀ j : Fin 10,
    TwistResidueLaw 439 (twists j) (sexticTraceNat 439 (twists j)) := by
  decide

#print axioms law_7
#print axioms law_43
#print axioms law_97
#print axioms law_151
#print axioms law_199
#print axioms law_271
#print axioms law_331
#print axioms law_379
#print axioms law_439

end Snowflake36a1
