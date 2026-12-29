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

import RHDyadicTowerV13
import DyadicWeilAtomV1

/-!
# The dyadic tower of `RHDyadicTowerV13` and the Weil three-point atom

`RHDyadicTowerV13.towerPacket N g z = Σ_{i ≤ N} z i · T_{i log 2} g`. In log coordinates it is the
tower of `logLift g.1` (`logLift_towerPacket`, `logLift_towerPacket_eq_tower`). Hence:

* `towerPacket_moments_iff`: for every repository test `g` (moments arbitrary),
  `WeilMomentConditionsV1 (towerPacket N g z) ↔ S(-1/2) z · m₋(g) = 0 ∧ S(1/2) z · m₊(g) = 0`, with
  the symbol `S c z = Σ_i z i 2^{c i}` and `m± (g) = mom (±1/2) (logLift g.1)`. The case `m± = 0` is
  `RHDyadicTowerV13.towerPacket_moments`; the case `S(±1/2) z = 0` needs no moment of `g`
  (`towerPacket_moments_of_symbol`).
* `towerPacket_eq_watomTower`: if `S(±1/2) z = 0` (and `1 ≤ N`), the log-lift of `towerPacket N g z`
  is a tower of Weil atoms of `logLift g.1` (`DyadicWeilAtomV1.tower_eq_watomTower`).

The sign bound `RHDyadicTowerV13.tower_arithmetic_nonpositive` is not extended here: its cross terms
use the moment condition of `g`.
-/

open MeasureTheory Set Real Finset
open scoped ContDiff

namespace AEGIS.DyadicTowerBridgeV1

open AEGIS.MomentKillV1 AEGIS.DyadicWeilAtomV1
open AEGIS.WeilLogCoordinateIsometryV21

/-- `packetSum` is the pointwise sum. -/
theorem packetSum_apply {n : ℕ} (z : Fin (n + 1) → ℂ) (gs : Fin (n + 1) → WeilCompactSmoothGV1)
    (x : ℝ) : (AEGIS.RHGramExpansionV13.packetSum z gs).1 x = ∑ i, z i * (gs i).1 x := by
  induction n with
  | zero =>
    simp [AEGIS.RHGramExpansionV13.packetSum, AEGIS.WeilMixedAlgebraV2.scalePacket]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

/-- The log-lift of the V13 tower. -/
theorem logLift_towerPacket (N : ℕ) (g : WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) (t : ℝ) :
    logLift (AEGIS.RHDyadicTowerV13.towerPacket N g z).1 t =
      ∑ i : Fin (N + 1), z i * logLift g.1 (t - (i : ℕ) * log 2) := by
  have e : ∀ i : Fin (N + 1), logLift g.1 (t - (i : ℕ) * log 2) =
      logLift (AEGIS.RHDyadicTowerV13.translates N g i).1 t := fun i =>
    (AEGIS.WeilThreeBlockTranslatedPacketsV22.logLift_translate g ((i : ℕ) * log 2) t).symm
  simp only [e]
  show logLift (AEGIS.RHGramExpansionV13.packetSum z (AEGIS.RHDyadicTowerV13.translates N g)).1 t =
    ∑ i, z i * logLift (AEGIS.RHDyadicTowerV13.translates N g i).1 t
  unfold logLift
  rw [packetSum_apply, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The symbol `S c z = Σ_i z i 2^{c i}`. -/
noncomputable def S (c : ℝ) {N : ℕ} (z : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i : Fin (N + 1), z i * ((exp (c * ((i : ℕ) * log 2)) : ℝ) : ℂ)

theorem mom_finTower {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (N : ℕ)
    (z : Fin (N + 1) → ℂ) (c : ℝ) :
    mom c (fun t => ∑ i : Fin (N + 1), z i * φ (t - (i : ℕ) * log 2)) = S c z * mom c φ := by
  have e : (fun v => (∑ i : Fin (N + 1), z i * φ (v - (i : ℕ) * log 2)) *
      ((exp (c * v) : ℝ) : ℂ)) = fun v =>
      ∑ i : Fin (N + 1), z i * (φ (v - (i : ℕ) * log 2) * ((exp (c * v) : ℝ) : ℂ)) := by
    funext v
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  show ∫ v, (∑ i : Fin (N + 1), z i * φ (v - (i : ℕ) * log 2)) * ((exp (c * v) : ℝ) : ℂ) = _
  rw [e, integral_finsetSum, S, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    have h : ∫ v, φ (v - (i : ℕ) * log 2) * ((exp (c * v) : ℝ) : ℂ) =
        ((exp (c * ((i : ℕ) * log 2)) : ℝ) : ℂ) * ∫ v, φ v * ((exp (c * v) : ℝ) : ℂ) :=
      mom_tr φ c ((i : ℕ) * log 2)
    rw [h]
    unfold mom
    ring
  · intro i _
    exact (integrable_tr_mul hc hs c ((i : ℕ) * log 2)).const_mul _

/-- Moments of the V13 tower, for every `g`. -/
theorem mom_towerPacket (N : ℕ) (g : WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) (c : ℝ) :
    mom c (logLift (AEGIS.RHDyadicTowerV13.towerPacket N g z).1) = S c z * mom c (logLift g.1) := by
  have hf : logLift (AEGIS.RHDyadicTowerV13.towerPacket N g z).1 =
      fun t => ∑ i : Fin (N + 1), z i * logLift g.1 (t - (i : ℕ) * log 2) :=
    funext (logLift_towerPacket N g z)
  rw [hf]
  exact mom_finTower (AEGIS.ExplicitBoundV1.logLift_continuous g)
    (AEGIS.ExplicitBoundV1.logLift_hasCompactSupport g) N z c

/-- **Exact moment conditions of the V13 tower.** -/
theorem towerPacket_moments_iff (N : ℕ) (g : WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) :
    WeilMomentConditionsV1 (AEGIS.RHDyadicTowerV13.towerPacket N g z) ↔
      S (-(1 / 2)) z * mom (-(1 / 2)) (logLift g.1) = 0 ∧
        S (1 / 2) z * mom (1 / 2) (logLift g.1) = 0 := by
  rw [AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom, mom_towerPacket, mom_towerPacket]

/-- If the symbol vanishes at `c = ±1/2`, the V13 tower of **every** repository test is moment-zero. -/
theorem towerPacket_moments_of_symbol (N : ℕ) (g : WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ)
    (hp : S (1 / 2) z = 0) (hm : S (-(1 / 2)) z = 0) :
    WeilMomentConditionsV1 (AEGIS.RHDyadicTowerV13.towerPacket N g z) :=
  (towerPacket_moments_iff N g z).mpr ⟨by rw [hm, zero_mul], by rw [hp, zero_mul]⟩

/-! ### The V13 tower as a centred tower and as a tower of Weil atoms -/

/-- Extension of `z : Fin (N+1) → ℂ` to `ℤ`, zero outside `[0, N]`. -/
noncomputable def ext (N : ℕ) (z : Fin (N + 1) → ℂ) (k : ℤ) : ℂ :=
  if h : 0 ≤ k ∧ k ≤ N then z ⟨k.toNat, by omega⟩ else 0

lemma sum_ext (N : ℕ) (z : Fin (N + 1) → ℂ) (F : ℤ → ℂ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, ext N z k * F k = ∑ i : Fin (N + 1), z i * F ((i : ℕ) : ℤ) := by
  rw [← Finset.sum_subset (s₁ := Icc (0 : ℤ) N) (Finset.Icc_subset_Icc (by omega) le_rfl)]
  · symm
    refine Finset.sum_bij' (fun i _ => ((i : ℕ) : ℤ))
      (fun k hk => ⟨k.toNat, by rw [Finset.mem_Icc] at hk; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i _
      have := i.isLt
      rw [Finset.mem_Icc]
      omega
    · intro k _
      exact Finset.mem_univ _
    · intro i _
      exact Fin.ext (by simp)
    · intro k hk
      rw [Finset.mem_Icc] at hk
      simp only [Int.toNat_of_nonneg hk.1]
    · intro i _
      have := i.isLt
      have hc : (0 : ℤ) ≤ ((i : ℕ) : ℤ) ∧ ((i : ℕ) : ℤ) ≤ N := ⟨by omega, by omega⟩
      simp only [ext, dif_pos hc]
      congr 2
  · intro k _ hk'
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk'
    have : ¬ (0 ≤ k ∧ k ≤ N) := by omega
    simp [ext, this]

lemma symbol_ext (N : ℕ) (z : Fin (N + 1) → ℂ) (c : ℝ) :
    ∑ k ∈ Icc (-(N : ℤ)) N, ext N z k * ((exp (c * ((k : ℝ) * log 2)) : ℝ) : ℂ) = S c z := by
  refine (sum_ext N z (fun k => ((exp (c * ((k : ℝ) * log 2)) : ℝ) : ℂ))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  simp only [Int.cast_natCast]

/-- The log-lift of the V13 tower is the centred tower of `DyadicWeilAtomV1`. -/
theorem logLift_towerPacket_eq_tower (N : ℕ) (g : WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) :
    logLift (AEGIS.RHDyadicTowerV13.towerPacket N g z).1 = tower N (ext N z) (logLift g.1) := by
  funext t
  rw [logLift_towerPacket]
  unfold tower
  refine Eq.trans ?_ (sum_ext N z (fun k => sh (logLift g.1) k t)).symm
  refine sum_congr rfl fun i _ => ?_
  simp only [sh, Int.cast_natCast]

/-- **The V13 tower with vanishing symbol is a tower of Weil atoms** of `logLift g.1`, for every
repository test `g`. -/
theorem towerPacket_eq_watomTower {N : ℕ} (hN : 1 ≤ N) (g : WeilCompactSmoothGV1)
    (z : Fin (N + 1) → ℂ) (hp : S (1 / 2) z = 0) (hm : S (-(1 / 2)) z = 0) :
    logLift (AEGIS.RHDyadicTowerV13.towerPacket N g z).1 = watomTower N (ext N z) (logLift g.1) := by
  rw [logLift_towerPacket_eq_tower]
  exact (tower_eq_watomTower hN (ext N z) (by rw [symbol_ext, hp]) (by rw [symbol_ext, hm])
    (logLift g.1)).symm

end AEGIS.DyadicTowerBridgeV1

#print axioms AEGIS.DyadicTowerBridgeV1.logLift_towerPacket
#print axioms AEGIS.DyadicTowerBridgeV1.mom_towerPacket
#print axioms AEGIS.DyadicTowerBridgeV1.towerPacket_moments_iff
#print axioms AEGIS.DyadicTowerBridgeV1.towerPacket_moments_of_symbol
#print axioms AEGIS.DyadicTowerBridgeV1.logLift_towerPacket_eq_tower
#print axioms AEGIS.DyadicTowerBridgeV1.towerPacket_eq_watomTower
