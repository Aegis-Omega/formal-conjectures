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

import Mathlib
import VortexMobiusResonanceV1

/-!
# MBR Type II: coherent-rectangle obstruction for bounded coefficients

For `m, l ∈ [A, A+K]` and `n ∈ [B, B+H)` with `k(A+K)² ≤ B` and `B+H ≤ (k+1)A²`,
the quotient `n / (m*l)` equals `k` for every triple. So every square wave
`r (m*l) n = (-1)^(n/(m*l))` has the same sign, and the bilinear form
`T(n) = Σ_{m,l} c(ml) r(ml)(n)` has no cancellation at all on that window.

The instance `A = 8(k+1)t`, `K = t`, `B = k(A+K)²` gives a window of exactly
`t²(48k² + 111k + 64)` integers ending at `(k+1)A² = 64(k+1)³t²`.
With `k ≍ N^{1/8}` (N = window height) the energy is `≍ N^{17/8}`.
This refutes a uniform `X^{2+ε}` energy bound for arbitrary bounded coefficients `α, β`.
It does **not** apply to `α = δ₁ − F*1`, `β = μ`.
-/

namespace VortexIdeas.MobiusResonanceV1
open Finset

theorem quot_const {k A K B H m l n : ℕ} (hA : 0 < A)
    (hm : m ∈ Icc A (A + K)) (hl : l ∈ Icc A (A + K)) (hn : n ∈ Ico B (B + H))
    (h1 : k * ((A + K) * (A + K)) ≤ B) (h2 : B + H ≤ (k + 1) * (A * A)) :
    n / (m * l) = k := by
  obtain ⟨hm1, hm2⟩ := mem_Icc.1 hm
  obtain ⟨hl1, hl2⟩ := mem_Icc.1 hl
  obtain ⟨hn1, hn2⟩ := mem_Ico.1 hn
  have hml : 0 < m * l := Nat.mul_pos (by omega) (by omega)
  apply Nat.div_eq_of_lt_le
  · calc k * (m * l) ≤ k * ((A + K) * (A + K)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hm2 hl2)
      _ ≤ n := h1.trans hn1
  · calc n < B + H := hn2
      _ ≤ (k + 1) * (A * A) := h2
      _ ≤ (k + 1) * (m * l) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hm1 hl1)

theorem coherent_energy (c : ℕ → ℝ) {k A K B H : ℕ} (hA : 0 < A)
    (h1 : k * ((A + K) * (A + K)) ≤ B) (h2 : B + H ≤ (k + 1) * (A * A)) :
    ∑ n ∈ Ico B (B + H),
        (∑ m ∈ Icc A (A + K), ∑ l ∈ Icc A (A + K), c (m * l) * (r (m * l) n : ℝ)) ^ 2 =
      H * (∑ m ∈ Icc A (A + K), ∑ l ∈ Icc A (A + K), c (m * l)) ^ 2 := by
  have hT : ∀ n ∈ Ico B (B + H),
      (∑ m ∈ Icc A (A + K), ∑ l ∈ Icc A (A + K), c (m * l) * (r (m * l) n : ℝ)) =
        (-1 : ℝ) ^ k * ∑ m ∈ Icc A (A + K), ∑ l ∈ Icc A (A + K), c (m * l) := by
    intro n hn
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [r, quot_const hA hm hl hn h1 h2]
    push_cast; ring
  rw [Finset.sum_congr rfl fun n hn => by rw [hT n hn], Finset.sum_const, Nat.card_Ico,
    Nat.add_sub_cancel_left, nsmul_eq_mul, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  norm_num

/-- The explicit rectangle family. -/
theorem rect_window (k t : ℕ) :
    k * ((8 * (k + 1) * t + t) * (8 * (k + 1) * t + t)) +
        t ^ 2 * (48 * k ^ 2 + 111 * k + 64) =
      (k + 1) * ((8 * (k + 1) * t) * (8 * (k + 1) * t)) := by
  ring

/-- Obstruction: with `α = β = 1` on `[A, A+K]` and any weight `c ≥ c₀ ≥ 0` there,
the window `[B, B+H)` (all `n < 64(k+1)³t²`) carries energy at least
`H · (t+1)⁴ · c₀²`, where `H = t²(48k²+111k+64)`. -/
theorem obstruction (k t : ℕ) (ht : 0 < t) (c : ℕ → ℝ) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (hc : ∀ m ∈ Icc (8 * (k + 1) * t) (8 * (k + 1) * t + t),
      ∀ l ∈ Icc (8 * (k + 1) * t) (8 * (k + 1) * t + t), c₀ ≤ c (m * l)) :
    let A := 8 * (k + 1) * t
    let B := k * ((A + t) * (A + t))
    let H := t ^ 2 * (48 * k ^ 2 + 111 * k + 64)
    (B + H = 64 * (k + 1) ^ 3 * t ^ 2) ∧
    ((H : ℝ) * ((t + 1 : ℕ) : ℝ) ^ 4 * c₀ ^ 2 ≤
      ∑ n ∈ Ico B (B + H),
        (∑ m ∈ Icc A (A + t), ∑ l ∈ Icc A (A + t), c (m * l) * (r (m * l) n : ℝ)) ^ 2) := by
  intro A B H
  have hA : 0 < A := by positivity
  have hw : B + H = (k + 1) * (A * A) := rect_window k t
  refine ⟨by rw [hw]; ring, ?_⟩
  rw [coherent_energy c hA le_rfl hw.le]
  have hcard : ((Icc A (A + t)).card : ℝ) = (t + 1 : ℕ) := by
    rw [Nat.card_Icc]; congr 1; omega
  have hsum : ((t + 1 : ℕ) : ℝ) ^ 2 * c₀ ≤
      ∑ m ∈ Icc A (A + t), ∑ l ∈ Icc A (A + t), c (m * l) := by
    have := Finset.sum_le_sum fun m hm =>
      (Finset.card_nsmul_le_sum (Icc A (A + t)) (fun l => c (m * l)) c₀ fun l hl => hc m hm l hl)
    rw [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard] at this
    calc ((t + 1 : ℕ) : ℝ) ^ 2 * c₀ = ((t + 1 : ℕ) : ℝ) * (((t + 1 : ℕ) : ℝ) * c₀) := by ring
      _ ≤ _ := this
  have h0 : 0 ≤ ((t + 1 : ℕ) : ℝ) ^ 2 * c₀ := by positivity
  have hsq := pow_le_pow_left₀ h0 hsum 2
  have hH : (0 : ℝ) ≤ H := by positivity
  calc (H : ℝ) * ((t + 1 : ℕ) : ℝ) ^ 4 * c₀ ^ 2
      = H * (((t + 1 : ℕ) : ℝ) ^ 2 * c₀) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq hH

#print axioms quot_const
#print axioms coherent_energy
#print axioms obstruction

end VortexIdeas.MobiusResonanceV1
