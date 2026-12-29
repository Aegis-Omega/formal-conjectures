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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisFeeV1
public import FormalConjecturesUtil.AegisQ20.New.Determinant.Twist.LongForms

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Thin losses and the secondary logarithm

Use a square root in the local jet error and a product of log b and (log x₁ + exp 1000) globally.
The smaller upper bound for denominators has to be exhibited, not
deduced by weakening New.Data.IsRegularFamily. The structures below
adapt the fields of New/Determinant/Twist/FitTwists.lean by Levent Alpöge,
readable edition by Anthropic, PBC, Apache-2.0,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207.
-/
noncomputable section
namespace New.Data
open Real Finset
variable {P : Parameters} (D : Data P)

abbrev squareUnit : ℝ := D.f * D.a * (D.logB * (D.logX₁ + Real.exp 1000))
abbrev squareBudget : ℝ := D.squareUnit / (D.m * D.k)

open scoped Classical in
def thinLoss (p : ℕ) : ℝ :=
  D.f * (Real.sqrt D.logB) * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

def thinAllowed (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.thinLoss p else
    if p = D.N then 2 * D.m * D.f * D.b else 0

structure SquareDenominator (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where
  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.squareBudget
  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

structure SquareFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where
  exists_denominator_bound (j : D.LiftIndex) : ∃ γ : ℕ → ℝ, D.SquareDenominator θ j γ

lemma thin_base (p : ℕ) : D.f * (Real.sqrt D.logB) * (D.a / p) ≤ D.thinLoss p := by
  have hl : 0 < D.logB := HasLogBound.pos D
  unfold thinLoss
  split
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ D.m by linarith only [D.ten_thousand_le_m]))) (by positivity)
  · simp

#print axioms thin_base
end New.Data
end
