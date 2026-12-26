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

import RHCanonicalNearPriceV1

/-!
# The canonical route's condition is a pure prime-term bound

From `RHCanonicalNearPriceV1`, the route closes if
`P + (24/7)E + R ≤ Rend + PE/200`. Here we bound the two positive
capacities by quantities already on the other side:

* `PE ≤ 4E` (pointwise `‖a+b‖² ≤ 2‖a‖² + 2‖b‖²`, each path vertex has degree ≤ 2);
* `Rend ≤ R` when there are at least two macros (every macro reserve is ≥ 0).

So, with at least two macros, the route condition forces
`P ≤ −(1193/350)·E`: the signed prime term alone must pay about `3.41·E`.
This does not prove RH and does not close the 13/8 window.
-/

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalPrimePayV1

open MeasureTheory
open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1 AEGIS.RHCanonicalNearArchBudgetV1

theorem sq_norm_integrable (u : WeilCompactSmoothGV1) :
    Integrable (fun t => ‖u.1 t‖ ^ 2) := by
  have hc : Continuous (fun t => ‖u.1 t‖ ^ 2) :=
    (u.2.1.continuous.norm).pow 2
  have hs : HasCompactSupport (fun t => ‖u.1 t‖ ^ 2) :=
    u.2.2.1.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hs

theorem energy_add_le (u v : WeilCompactSmoothGV1) :
    energy (addPacket u v).1 ≤ 2 * energy u.1 + 2 * energy v.1 := by
  unfold energy
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((sq_norm_integrable u).const_mul 2) ((sq_norm_integrable v).const_mul 2)]
  apply integral_mono (sq_norm_integrable (addPacket u v))
    (((sq_norm_integrable u).const_mul 2).add ((sq_norm_integrable v).const_mul 2))
  intro t
  change ‖u.1 t + v.1 t‖ ^ 2 ≤ 2 * ‖u.1 t‖ ^ 2 + 2 * ‖v.1 t‖ ^ 2
  have h := norm_add_le (u.1 t) (v.1 t)
  have h0 : 0 ≤ ‖u.1 t + v.1 t‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖u.1 t‖ - ‖v.1 t‖), norm_nonneg (u.1 t), norm_nonneg (v.1 t)]

variable {L : ℝ} {g : WeilCompactSmoothGV1} (d : FineLocalization L g)

theorem near_pair_energy_le : macroNearPairEnergy d ≤ 4 * macroEnergy d := by
  classical
  let e (b : Fin (d.n / 64 + 1)) := energy (macroPackets d b).1
  have hle : (∑ b, ∑ c ∈ pathNeighbors (d.n / 64) b, energy (macroPairPacket d b c).1) ≤
      ∑ b, ∑ c ∈ pathNeighbors (d.n / 64) b, (2 * e b + 2 * e c) :=
    Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => energy_add_le _ _
  have hsplit : (∑ b, ∑ c ∈ pathNeighbors (d.n / 64) b, (2 * e b + 2 * e c)) =
      2 * (∑ b, ∑ _c ∈ pathNeighbors (d.n / 64) b, e b) +
        2 * ∑ b, ∑ c ∈ pathNeighbors (d.n / 64) b, e c := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hcomm := path_sum_comm (d.n / 64) (fun _ c => e c)
  have hleft := path_sum_left (d.n / 64) e
  have h0 : 0 ≤ e 0 := energy_nonnegative _
  have hl : 0 ≤ e (Fin.last (d.n / 64)) := energy_nonnegative _
  have hE : macroEnergy d = ∑ b, e b := rfl
  unfold macroNearPairEnergy
  linarith

theorem macro_reserve_nonneg (b : Fin (d.n / 64 + 1)) :
    0 ≤ -(B (macroPackets d b) (macroPackets d b)).re := by
  have hb := AEGIS.RHCanonicalBlockBudgetV1.canonical_block_coercive d (64 * b.val)
    (AEGIS.RHFiniteContiguousBlocksV1.blockCount d.n b)
    (AEGIS.RHFiniteContiguousBlocksV1.block_fits d.n b)
    ((AEGIS.RHFiniteContiguousBlocksV1.blockCount_le d.n b).trans (by decide))
  change (1 / 10 : ℝ) * energy (macroPackets d b).1 ≤
    -(B (macroPackets d b) (macroPackets d b)).re at hb
  linarith [energy_nonnegative (macroPackets d b).1]

theorem endpoint_reserve_le (h2 : 1 ≤ d.n / 64) :
    macroEndpointReserve d ≤ macroDiagonalReserve d := by
  classical
  have hne : (0 : Fin (d.n / 64 + 1)) ≠ Fin.last (d.n / 64) := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hsub : ({0, Fin.last (d.n / 64)} : Finset (Fin (d.n / 64 + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun b => -(B (macroPackets d b) (macroPackets d b)).re)
    (fun b _ _ => macro_reserve_nonneg d b)
  rw [Finset.sum_pair hne] at hs
  unfold macroEndpointReserve macroDiagonalReserve
  rw [← Finset.sum_neg_distrib]
  linarith

/-- With at least two macros, the canonical route condition is a pure bound
on the signed prime term: `P ≤ −(1193/350)·E`. -/
theorem route_condition_forces_prime_bound (h2 : 1 ≤ d.n / 64)
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) :
    (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re ≤ -(1193 / 350 : ℝ) * macroEnergy d := by
  linarith [near_pair_energy_le d, endpoint_reserve_le d h2]

end AEGIS.RHCanonicalPrimePayV1

#print axioms AEGIS.RHCanonicalPrimePayV1.energy_add_le
#print axioms AEGIS.RHCanonicalPrimePayV1.near_pair_energy_le
#print axioms AEGIS.RHCanonicalPrimePayV1.endpoint_reserve_le
#print axioms AEGIS.RHCanonicalPrimePayV1.route_condition_forces_prime_bound
