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

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
public import OAI.NumberTheory.Transcendence.Torsion.Tate

/-! # Compatibility of the finite, adelic and p-adic cyclotomic characters -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.Local

lemma cycQ_toZModPow (p : ℕ) [Fact p.Prime] (g : GQ) (n : ℕ) :
    PadicInt.toZModPow n (cycQ p g).val = (modCyc (p^n) g).val := by
  rw [modCyc_apply]
  exact cyclotomicCharacter.toZModPow ..

lemma proj_cycHat (p : Nat.Primes) (g : GQ) :
    ZHat.proj p (cycHat g) = cycQ p.val g := by
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  rw [cycQ_toZModPow, ZHat.proj_apply, ← ZHat.mod_prime_pow, mod_cycHat]

lemma cycHat_apply (g : GQ) (p : Nat.Primes) :
    (cycHat g).val p = cycQ p.val g :=
  proj_cycHat p g

end OAI.NumberTheory.Transcendence.Arith.Local
