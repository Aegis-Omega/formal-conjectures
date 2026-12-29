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

module

public import FormalConjecturesUtil.AegisQ20.AegisFixedRiemannV1

/-!
# External probe for the official RH statement

The official file `FormalConjectures/Millennium/RiemannHypothesis.lean` stays byte-identical to
upstream. This probe checks the Q20 term against Mathlib's `_root_.RiemannHypothesis` from
outside any namespace, and prints its axioms for the audit gate.
-/

example : _root_.RiemannHypothesis := AegisOmega.fixed_riemannHypothesis

#print axioms AegisOmega.fixed_riemannHypothesis
