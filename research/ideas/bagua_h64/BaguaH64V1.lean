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

import Mathlib.Data.ZMod.Basic

/-!
# Bagua / H64: where the prime bias lives among the 64 six-line symbols

Read the low six bits of an integer as a six-line symbol (line k = bit k, 1 = yang).
The lower half is bits 0–2, the upper half bits 3–5.

* `odd_sq_lower_half`: every odd square has the same lower half (yang, yin, yin),
  i.e. odd squares are ≡ 1 mod 8.
* `four_roots`: each class ≡ 1 mod 8 has exactly four odd square roots mod 64; other odd
  classes have none.
* `cube_bijective`: cubing permutes the odd classes mod 64 (so, unlike mod 9, prime cubes carry
  no bias here).
* `walsh_bias`: with `N a` = number of square roots of `a` mod 64, the Walsh transform
  `∑_{a odd} (-1)^{a·s} N a` equals `32 · (-1)^{s₀}` (s₀ = bit 0 of s) when the upper half of `s` is empty
  (s < 8) and `0` otherwise. By Rubinstein–Sarnak this is the mean (−1 times it, /32) of the
  normalized Walsh coefficient of primes: the bias is confined to the lower half.
-/

namespace CleanRH.BaguaH64V1

/-- Number of square roots of `a` modulo 64. -/
def roots (a : ℕ) : ℕ := ((Finset.range 64).filter fun c => c * c % 64 = a).card

/-- Number of yang lines among the low `k` bits. -/
def popc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + popc k (n / 2)

/-- Walsh sign of `a` at mask `s` is `+1` iff `odd a s` is false. -/
def odd (a s : ℕ) : Bool := popc 6 (Nat.land a s) % 2 == 1

theorem odd_sq_lower_half : ∀ c < 64, c % 2 = 1 → c * c % 64 % 8 = 1 := by decide

theorem four_roots : ∀ a < 64, a % 2 = 1 → roots a = if a % 8 = 1 then 4 else 0 := by decide

theorem cube_bijective : ∀ a < 64, a % 2 = 1 →
    ((List.range 64).filter fun c => c % 2 = 1 ∧ c ^ 3 % 64 = a).length = 1 := by decide

/-- Square-root count as a list computation (kernel-reducible). -/
def rootsL (a : ℕ) : ℕ := ((List.range 64).filter fun c => c * c % 64 = a).length

theorem rootsL_eq : ∀ a < 64, rootsL a = roots a := by decide

/-- Positive and negative parts of the Walsh transform `∑_{a odd} (-1)^{popcount(a ∧ s)} N(a)`. -/
def walshPos (s : ℕ) : ℕ :=
  (((List.range 64).filter fun a => a % 2 = 1 ∧ odd a s = false).map rootsL).sum

def walshNeg (s : ℕ) : ℕ :=
  (((List.range 64).filter fun a => a % 2 = 1 ∧ odd a s = true).map rootsL).sum

/-- The Walsh transform is `+32` for even masks `s < 8`, `−32` for odd masks `s < 8`,
and `0` for every mask touching the upper half. -/
theorem walsh_bias : ∀ s < 64,
    walshPos s + (if s < 8 ∧ s % 2 = 1 then 32 else 0) =
      walshNeg s + (if s < 8 ∧ s % 2 = 0 then 32 else 0) := by decide

end CleanRH.BaguaH64V1

#print axioms CleanRH.BaguaH64V1.four_roots
#print axioms CleanRH.BaguaH64V1.cube_bijective
#print axioms CleanRH.BaguaH64V1.walsh_bias
