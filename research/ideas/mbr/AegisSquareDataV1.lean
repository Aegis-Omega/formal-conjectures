import AegisFeeV1
import New.Determinant.Twist.LongForms

/-!
# The two powers of the long logarithm

Use one power in the local error and two in the global allowance.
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

abbrev squareUnit : ℝ := D.f * D.a * D.logB ^ 2
abbrev squareBudget : ℝ := D.squareUnit / (D.m * D.k)

open scoped Classical in
def thinLoss (p : ℕ) : ℝ :=
  D.f * D.logB * (D.a / p * (if D.IsPlusMinusOneModLifts p then D.m else 1))

def thinAllowed (p : ℕ) : ℝ :=
  if p ∈ D.smallNonsplitPrimes then 2 * D.thinLoss p else
    if p = D.N then 2 * D.m * D.f * D.b else 0

structure SquareDenominator (θ : PrimePadicIso → D.MFoldTwist) (j : D.LiftIndex) (γ : ℕ → ℝ) :
    Prop where
  sum_le (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime) : ∑ ℓ ∈ T, γ ℓ ≤ D.squareBudget
  hasDenominatorsLe (ι : PrimePadicIso) : D.HasDenominatorsLe ι.2 ((θ ι).powTwist j) j (γ ι.1)

structure SquareFamily (θ : PrimePadicIso → D.MFoldTwist) : Prop extends D.HasSmallRatios θ where
  exists_denominator_bound (j : D.LiftIndex) : ∃ γ : ℕ → ℝ, D.SquareDenominator θ j γ

lemma thin_base (p : ℕ) : D.f * D.logB * (D.a / p) ≤ D.thinLoss p := by
  have hl : 0 < D.logB := HasLogBound.pos D
  unfold thinLoss
  split
  · exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ D.m by linarith only [D.ten_thousand_le_m]))) (by positivity)
  · simp

#print axioms thin_base
end New.Data
end
