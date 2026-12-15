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
/- This file was copied from openai/math (lean/OAI) and was modified. -/
module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Target
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement

/-!
# Critical line by the finite comparison

The deduction of Theorem 1.1 given:

* `Primes.PrimeTarget` and `HasDigitPrimes` — prime inputs;
* `ArithmeticBound` — upper bound on normalized excess price;
* `GainLowerBound` — geometric construction giving a lower bound on the same quantity.

Cf. the end of the chapter "The finite comparison".
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Filter

public theorem critical_line_of_comparison (excess : Primes.PrimeTarget)
    (digits : HasDigitPrimes) (upper : ArithmeticBound)
    (lower : GainLowerBound) : CriticalLine := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨K, _, _, _, cheb, freq⟩ := excess failure
  obtain ⟨Q, large⟩ := digits K 1000000
  obtain ⟨g, params, often⟩ := freq Q.q Q.prime_q
  obtain ⟨H, J, bound⟩ := upper K cheb Q
  obtain ⟨C, build⟩ := lower K Q large.le params H J
  obtain ⟨B, cap⟩ := bound params g C
  obtain ⟨R, hR⟩ := exists_gt B
  apply often
  filter_upwards [build R, cap] with s exampleData bounded hExcess
  obtain ⟨E, _, _, ι, _, n, _, V, lows, y, adm, le_gain⟩ := exampleData
  exact hR.not_ge (le_gain.trans (bounded hExcess adm))

end OAI.NumberTheory.ExtendedRiemannHypothesis
