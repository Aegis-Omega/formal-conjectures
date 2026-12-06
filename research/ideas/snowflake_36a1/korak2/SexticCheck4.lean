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

theorem law_31 : ∀ j : Fin 10,
    TwistResidueLaw 31 (twists j) (sexticTraceNat 31 (twists j)) := by
  decide

theorem law_73 : ∀ j : Fin 10,
    TwistResidueLaw 73 (twists j) (sexticTraceNat 73 (twists j)) := by
  decide

theorem law_127 : ∀ j : Fin 10,
    TwistResidueLaw 127 (twists j) (sexticTraceNat 127 (twists j)) := by
  decide

theorem law_181 : ∀ j : Fin 10,
    TwistResidueLaw 181 (twists j) (sexticTraceNat 181 (twists j)) := by
  decide

theorem law_229 : ∀ j : Fin 10,
    TwistResidueLaw 229 (twists j) (sexticTraceNat 229 (twists j)) := by
  decide

theorem law_307 : ∀ j : Fin 10,
    TwistResidueLaw 307 (twists j) (sexticTraceNat 307 (twists j)) := by
  decide

theorem law_367 : ∀ j : Fin 10,
    TwistResidueLaw 367 (twists j) (sexticTraceNat 367 (twists j)) := by
  decide

theorem law_421 : ∀ j : Fin 10,
    TwistResidueLaw 421 (twists j) (sexticTraceNat 421 (twists j)) := by
  decide

theorem law_487 : ∀ j : Fin 10,
    TwistResidueLaw 487 (twists j) (sexticTraceNat 487 (twists j)) := by
  decide

#print axioms law_31
#print axioms law_73
#print axioms law_127
#print axioms law_181
#print axioms law_229
#print axioms law_307
#print axioms law_367
#print axioms law_421
#print axioms law_487

end Snowflake36a1
