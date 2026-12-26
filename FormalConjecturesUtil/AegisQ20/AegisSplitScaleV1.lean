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

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
Adapted from Levent Alpöge's proof, Anthropic readable edition, grh/src,
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
New/Reduction/Data/Existence.lean. We separate two independent dimensions.
-/
public import FormalConjecturesUtil.AegisQ20.New.Reduction.Data.Existence

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Separate costs of prime windows and sparse places

Only the prime windows have to pay for the size of q₂². The sparse condition
asks for the actual places and their cardinality, with no prime modulus in
the dimension of the Behrend cube.
-/
namespace New
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

structure Parameters.PrimeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  log_W_le : 100 * (6 * log W + 1) ≤ y
  const_le : 1e12 * P.constantBound ≤ log W
  mul_y_le_W : 2e6 * y ≤ W
  classNumber_le : 2 * classNumber P.K + 2 ≤ W
  n_pos : 0 < n
  add_one_le : n + 1 ≤ W
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * log W

def Parameters.SparseScale (P : Parameters) (y W : ℝ) : Prop :=
    ∀ m r s : ℕ, exp (y / 2) ≤ m → (m : ℝ) ≤ 2 * exp (y / 2) →
      (r : ℝ) ≤ 3 * exp (5 * y) → 2 ^ s = m ^ 22 → (s : ℝ) ≤ 32 * y →
      ∃ T : Finset (P.Φ s), (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
        (towerDeg s : ℝ) ≤ #T * W ^ 6 ∧ P.IsSparse s ((r + 1 - m) * (5 * r)) T

end New

namespace AegisOmega.Discrete.Lift
open Real
noncomputable section

def ell (y : ℝ) := log (20736 * y)
def side (y : ℝ) := √((22 * y + 44) * ell y)
def splitBudget (y : ℝ) := (side y + ell y) / 3

end
end AegisOmega.Discrete.Lift
