import Mathlib

/-- The exponent inequality `h_exp` of `EnergyEstimate.lean:314` already holds with `9` in place
of `11`, under the same hypotheses (`512000 n⁹ ≤ k`, `numSieved ≤ f`, `0 < n⁹ f`). -/
theorem energy_exp_nine {n f k numSieved : ℕ} (h_rank : 512000 * n ^ 9 ≤ k)
    (h_numSieved : numSieved ≤ f) (h_pos : 0 < n ^ 9 * f) :
    2403 * n ^ 9 * f + n ^ 9 * f + 2 * k * f + (10 + 6 * k * numSieved) ≤ 9 * (k * f) := by
  have h1 := Nat.mul_le_mul_right f h_rank
  have h2 := Nat.mul_le_mul_left k h_numSieved
  nlinarith

/-- With `8` it fails: take `n = 1`, `f = 1`, `k = 512000`, `numSieved = 1`. -/
theorem energy_exp_eight_fails :
    ¬ (2403 * 1 ^ 9 * 1 + 1 ^ 9 * 1 + 2 * 512000 * 1 + (10 + 6 * 512000 * 1) ≤ 8 * (512000 * 1)) := by
  norm_num

/-- `MomentBounds.eight_mul_M_pow_mul_identitySecondMoment_le` uses `23 f + 1 ≤ 5 k f`;
`23 f + 1 ≤ 1 · k f` already holds for `k ≥ 1000`, `f ≥ 1`. -/
theorem moment_exp_one {f k : ℕ} (hk : 1000 ≤ k) (hf : 1 ≤ f) : 23 * f + 1 ≤ 1 * (k * f) := by
  nlinarith

#print axioms energy_exp_nine
#print axioms energy_exp_eight_fails
#print axioms moment_exp_one
