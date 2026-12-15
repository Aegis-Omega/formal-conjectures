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

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Chebotarev
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Excess

/-!
# From zeros to prime excess

Statement interface. For the proof see `Primes.Theorem`.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Filter

/-- Prime excess lemma needed for the main argument (cf. Lemma a:target).

Here we select the top field; `q` can be any prime;
split/principal hypotheses are not needed until we do arithmetic with digits, and
primes for that purpose are supplied separately (see `HasDigitPrimes`).
Frequency in `Scale.large` means arbitrarily large scale with fixed parameters including `q`;
see `Primes.Scale` for our exponents, regularity, and asymptotic conventions.
`Chebotarev` is the qualitative input also needed for the same field in the boost step. -/
def PrimeTarget : Prop :=
  ¬ CriticalLine →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K),
      Chebotarev K ∧
        ∀ q : ℕ, q.Prime → ∃ (h : Gal(K/ℚ)) (P : ScaleParams),
          ∃ᶠ s in Scale.large q P, s.Excess h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
