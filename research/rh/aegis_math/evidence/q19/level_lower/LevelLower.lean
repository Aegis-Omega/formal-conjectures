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

import New.UpperBound.Size.ArchimedeanSize

open Finset Real
namespace New.Data
open Parameters Stirling

/-- `mul_jetSize_sub_mainPrimeSum_sub_le` with the lower end of the level window relaxed by `δ`:
each unit of `log N` below `logLevelTarget` costs exactly `a` in the excess. -/
theorem mul_jetSize_sub_le_of_lower {P : Parameters} (D : Data P) {δ : ℝ}
    (h : D.logLevelTarget - δ ≤ log D.N) :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤
      63 / 2 * (D.a * D.logB) + D.a * δ := by
  set w : ℝ := (∑ τ : D.Φ, log (D.weight τ)) / D.f
  set G : ℝ := log (D.M * D.rootDisc / (2 * Real.pi))
  have level : D.m * (w + G) - (G + 15 / 2 * D.logB) - δ ≤ log D.N := by
    have e : D.logLevelTarget = D.m * (w + G) - (G + 15 / 2 * D.logB) := by
      simp only [logLevelTarget, w, G]; ring
    linarith
  have h_stirling : D.m * (1 + log D.a / 2) ≤ D.a * D.logB := D.le_of_hasLogBound
  have h_size : G ≤ 23 * D.logB := le_of_abs_le D.abs_log_M_mul_rootDisc_le
  have h_a : (0 : ℝ) ≤ D.a := Nat.cast_nonneg _
  have h_js := D.jetSize_sub_mainPrimeSum_le
  have hm : (0 : ℝ) ≤ D.m := Nat.cast_nonneg _
  have h1 : D.m * (D.jetSize D.a - D.mainPrimeSum) ≤ D.m * (D.a * (w + G) + (1 + log D.a / 2)) :=
    mul_le_mul_of_nonneg_left h_js hm
  have h2 : D.a * (D.m * (w + G) - (G + 15 / 2 * D.logB) - δ) ≤ D.a * log D.N :=
    mul_le_mul_of_nonneg_left level h_a
  have h3 : D.a * G ≤ D.a * (23 * D.logB) := mul_le_mul_of_nonneg_left h_size h_a
  nlinarith [h1, h2, h3, h_stirling]

/-- The original is the case `δ = 0`. -/
example {P : Parameters} (D : Data P) :
    D.m * (D.jetSize D.a - D.mainPrimeSum) - D.a * log D.N ≤ 32 * (D.a * D.logB) := by
  have h := D.mul_jetSize_sub_le_of_lower (δ := 0) (by simpa using D.log_N_mem_Icc_logLevelTarget.1)
  have : (0 : ℝ) ≤ D.a * D.logB := mul_nonneg (Nat.cast_nonneg _) (HasLogBound.pos D).le
  linarith

end New.Data
#print axioms New.Data.mul_jetSize_sub_le_of_lower
