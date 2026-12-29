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

import DyadicTowerSignV1

/-!
# Dyadic combs of different narrow packets

`comb N g z = Σ_{i ≤ N} z i · T_{i log 2} (g i)` with **different** repository tests `g i`, all of
half-width `2^{-m}` about the same centre `a`: in log coordinates, an arbitrary test supported in
`N + 1` intervals of length `2^{1-m}` at the dyadic positions `a + i log 2`.

* `norm_logCross_le_t`: `‖logCross p q u‖ ≤ (t E p + E q / t) / 2` for every `t > 0`
  (`2ab ≤ t a² + b²/t`).
* `comb_cross_le`: for `p`, `q` of half-width `r ≤ 1/1024` (single-sample condition at gap `k`),
  `‖B (T_{d1} p) (T_{d2} q)‖ ≤ cgap k · (t E p + E q / t) / 2`, `d2 - d1 = k log 2`, every `t > 0`;
  no moment condition (prime part: the only prime power is `2^k`; Archimedean part:
  `DyadicTowerSignV1.separated_arch_norm_le`).
* `gram_re_le_w`: the Gram bound of `RHGramExpansionV13.gram_re_le` with energies `E i` per
  packet, choosing `t = ‖z i‖ / ‖z j‖` per pair.
* `comb_arithmetic_nonpositive`: `Re W(comb N g z) ≤ 0` for `m ≥ max 10 (N+2)`, every `g`, `z`.
* `comb_moments_iff`, `comb_zero_side`: the comb is moment-zero iff
  `Σ_i z i 2^{∓i/2} m∓(g i) = 0`, and then its zero side is nonnegative.

Same quantifiers as `RHDyadicTowerV13.dyadic_tower` (`m` depends on `N`). Not RH.
-/

open Set Complex Finset MeasureTheory
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section

namespace AEGIS.DyadicCombSignV1
open AEGIS.WeilMixedClosureV2
open AEGIS.WeilMixedAlgebraV2
open AEGIS.WeilDisjointEnergyV2
open AEGIS.WeilThreeBlockTranslatedPacketsV22
open AEGIS.WeilThreeBlockCrossPrimeV28
open AEGIS.WeilSeparatedArchBridgeV31
open AEGIS.WeilWidthArchCorrelationV25
open AEGIS.WeilLogCoordinateIsometryV21
open AEGIS.RHDyadicDiagonalV13
open AEGIS.RHDyadicWindowV13
open AEGIS.RHGramExpansionV13
open AEGIS.WeilAutocorrelationExplicitFormulaV10
open AEGIS.RHDyadicTowerV13
open AEGIS.DyadicTowerSignV1

/-! ### Cross correlation of two packets -/

lemma amgm_t (x y t : ℝ) (ht : 0 < t) : x * y ≤ (t * x ^ 2 + y ^ 2 / t) / 2 := by
  have key : (t * x ^ 2 + y ^ 2 / t) / 2 - x * y = (t * x - y) ^ 2 / (2 * t) := by
    field_simp; ring
  have : 0 ≤ (t * x - y) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem norm_logCross_le_t (p q : WeilCompactSmoothGV1) (u t : ℝ) (ht : 0 < t) :
    ‖logCrossV28 p q u‖ ≤ (t * energy p.1 + energy q.1 / t) / 2 := by
  let M : ℝ → ℝ := fun v =>
    (t * ‖logLift p.1 (v + u)‖ ^ 2 + ‖logLift q.1 v‖ ^ 2 / t) / 2
  have hM : Integrable M :=
    (((shifted_logLift_sq_integrable_v25 p u).const_mul t).add
      ((logLift_sq_integrable_v25 q).div_const t)).div_const 2
  have hpoint : ∀ v : ℝ, ‖logLift p.1 (v + u) * conj (logLift q.1 v)‖ ≤ M v := by
    intro v
    simpa [M, norm_mul, norm_conj] using amgm_t ‖logLift p.1 (v + u)‖ ‖logLift q.1 v‖ t ht
  calc ‖logCrossV28 p q u‖ ≤ ∫ v, ‖logLift p.1 (v + u) * conj (logLift q.1 v)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ v, M v := integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => norm_nonneg _)
        hM (Filter.Eventually.of_forall hpoint)
    _ = (t * (∫ v, ‖logLift p.1 (v + u)‖ ^ 2) + (∫ v, ‖logLift q.1 v‖ ^ 2) / t) / 2 := by
        simp only [M]
        rw [integral_div, integral_add ((shifted_logLift_sq_integrable_v25 p u).const_mul t)
          ((logLift_sq_integrable_v25 q).div_const t), integral_const_mul, integral_div]
    _ = _ := by rw [shifted_logLift_sq_integral_v25, logLift_energy_eq_packet_energy]

theorem mixed_zero_outside (p q : WeilCompactSmoothGV1) (plo phi qlo qhi u : ℝ)
    (hp : LogSupportIn p plo phi) (hq : LogSupportIn q qlo qhi)
    (hu : u < plo - qhi ∨ phi - qlo < u) : mixed p q (Real.exp u) = 0 := by
  have hc := logCross_zero_outside p q plo phi qlo qhi u hp hq hu
  rw [logCross_eq_mixed_v28] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by simp)

/-- **Cross term of two different narrow packets at a dyadic gap**, no moment condition. -/
theorem comb_cross_le (p q : WeilCompactSmoothGV1) (r a d1 d2 : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hr0 : 0 < r) (hr : 2 * r ≤ 1 / (2 : ℝ) ^ (k + 1)) (hr1024 : r ≤ 1 / 1024)
    (hp : HalfWidthAt p r a) (hq : HalfWidthAt q r a) (hgap : d2 - d1 = k * Real.log 2)
    (t : ℝ) (ht : 0 < t) :
    ‖B (translatePacket p d1) (translatePacket q d2)‖ ≤
      cgap k * ((t * energy p.1 + energy q.1 / t) / 2) := by
  set P := translatePacket p d1
  set Q := translatePacket q d2
  set E' := (t * energy p.1 + energy q.1 / t) / 2 with hE'
  have hE0 : 0 ≤ E' := by
    have := energy_nonnegative p.1; have := energy_nonnegative q.1
    have : 0 ≤ energy q.1 / t := div_nonneg (energy_nonnegative q.1) ht.le
    rw [hE']; nlinarith
  have hP : LogSupportIn P (a - r + d1) (a + r + d1) := translate_logSupportIn p d1 _ _ hp
  have hQ : LogSupportIn Q (a - r + d2) (a + r + d2) := translate_logSupportIn q d2 _ _ hq
  have hR : ∀ u, ‖logCrossV28 P Q u‖ ≤ E' := fun u => by
    have h := norm_logCross_le_t P Q u t ht
    rwa [translate_energy, translate_energy] at h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_two_gt_d9
  have hkl : Real.log 2 ≤ k * Real.log 2 := by nlinarith
  have hzero_nat : ∀ n : ℕ, 0 < n → mixed P Q (n : ℝ) = 0 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have h := mixed_zero_outside P Q _ _ _ _ (Real.log n) hP hQ (Or.inr (by linarith))
    rwa [Real.exp_log hnpos] at h
  have hzero_inv : ∀ n : ℕ, 0 < n → n ≠ 2 ^ k → mixed P Q ((n : ℝ)⁻¹) = 0 := by
    intro n hn hne
    have hfar0 : 2 * r < |Real.log (n : ℝ) - k * Real.log 2| := by
      by_contra h
      exact hne (nat_eq_pow_of_log_window k hk r hr0 hr hn (le_of_not_gt h))
    have hu : -Real.log (n : ℝ) < (a - r + d1) - (a + r + d2) ∨
        (a + r + d1) - (a - r + d2) < -Real.log (n : ℝ) := by
      rcases lt_abs.mp hfar0 with h | h
      · left; linarith
      · right; linarith
    have h := mixed_zero_outside P Q _ _ _ _ (-Real.log n) hP hQ hu
    rwa [Real.exp_neg, Real.exp_log (by exact_mod_cast hn)] at h
  have hcenter : mixed P Q 1 = 0 := by
    have h := mixed_zero_outside P Q _ _ _ _ 0 hP hQ (Or.inr (by linarith))
    rwa [Real.exp_zero] at h
  have hP1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hidx : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  have hsingle : WeilPrimeSumV1 (mixed P Q) = WeilPrimeTermV1 (mixed P Q) (2 ^ k - 1) := by
    unfold WeilPrimeSumV1
    apply tsum_eq_single (2 ^ k - 1)
    intro n hn
    have hne : n + 1 ≠ 2 ^ k := by omega
    simp only [WeilPrimeTermV1, hzero_nat (n + 1) (by omega),
      hzero_inv (n + 1) (by omega) hne, mul_zero, add_zero]
  set X := mixed P Q (((2 : ℝ) ^ k)⁻¹) with hX
  have hXb : dyadicHalf k * ‖X‖ ≤ E' := by
    have h := logCross_eq_mixed_v28 P Q (-(k * Real.log 2))
    have hx : Real.exp (-(k * Real.log 2)) = ((2 : ℝ) ^ k)⁻¹ := by
      rw [Real.exp_neg, exp_k_log_two]
    rw [hx] at h
    have hc : Real.exp (-(k * Real.log 2) / 2) = dyadicHalf k := rfl
    rw [hc, ← hX] at h
    have := hR (-(k * Real.log 2))
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dyadicHalf_pos k)] at this
    exact this
  have hdh2 : dyadicHalf k * dyadicHalf k = ((2 : ℝ) ^ k)⁻¹ := by
    unfold dyadicHalf
    rw [← Real.exp_add, show -(k * Real.log 2) / 2 + -(k * Real.log 2) / 2 = -(k * Real.log 2) by ring,
      Real.exp_neg, exp_k_log_two]
  have hprime : ‖WeilPrimeSumV1 (mixed P Q)‖ ≤ Real.log 2 * dyadicHalf k * E' := by
    rw [hsingle]
    unfold WeilPrimeTermV1
    simp only [hidx]
    have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
    rw [hzero_nat (2 ^ k) (by omega), hcast, ← hX, zero_add, vonMangoldt_two_pow k hk]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
    have hn : ‖(1 / ((((2 : ℝ) ^ k : ℝ)) : ℂ))‖ = ((2 : ℝ) ^ k)⁻¹ := by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
        one_div]
    have hcast2 : (((2 ^ k : ℕ) : ℝ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) := by rw [hcast]
    rw [show ((2 ^ k : ℕ) : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hcast2]; push_cast; ring, hn,
      ← hdh2]
    have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hdh0 := (dyadicHalf_pos k).le
    calc Real.log 2 * (dyadicHalf k * dyadicHalf k * ‖X‖)
        = Real.log 2 * dyadicHalf k * (dyadicHalf k * ‖X‖) := by ring
      _ ≤ Real.log 2 * dyadicHalf k * E' :=
          mul_le_mul_of_nonneg_left hXb (mul_nonneg hlog0 hdh0)
  have harch : ‖WeilArchimedeanIntegralV1 (mixed P Q)‖ ≤ (1 / 100 : ℝ) * E' := by
    have h := separated_arch_norm_le P Q (a - r + d1) (a + r + d1) (a - r + d2) (a + r + d2) E'
      hP hQ (by linarith) (by linarith) hR
    have h8 : 2 * E' * ((a + r + d2 - (a - r + d1)) - ((a - r + d2) - (a + r + d1))) = 8 * r * E' := by
      ring
    rw [h8] at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - 8 * r) hE0]
  unfold B WeilExplicitRightSideV1
  rw [hcenter, mul_zero, add_zero]
  calc _ ≤ ‖WeilPrimeSumV1 (mixed P Q)‖ + ‖WeilArchimedeanIntegralV1 (mixed P Q)‖ := norm_add_le _ _
    _ ≤ Real.log 2 * dyadicHalf k * E' + (1 / 100 : ℝ) * E' := add_le_add hprime harch
    _ = cgap k * E' := by unfold cgap; ring

/-! ### Gram bound with an energy per packet -/

lemma re_offdiag_le_w (zi zj b : ℂ) (c Ei Ej : ℝ) (hc : 0 ≤ c) (hEi : 0 ≤ Ei) (hEj : 0 ≤ Ej)
    (hb : ∀ t : ℝ, 0 < t → ‖b‖ ≤ c * ((t * Ei + Ej / t) / 2)) :
    (zi * star zj * b).re ≤ c * ((‖zi‖ ^ 2 * Ei + ‖zj‖ ^ 2 * Ej) / 2) := by
  have hre : (zi * star zj * b).re ≤ ‖zi‖ * ‖zj‖ * ‖b‖ := by
    calc (zi * star zj * b).re ≤ ‖zi * star zj * b‖ := Complex.re_le_norm _
      _ = ‖zi‖ * ‖zj‖ * ‖b‖ := by rw [norm_mul, norm_mul, norm_star]
  have hR0 : 0 ≤ c * ((‖zi‖ ^ 2 * Ei + ‖zj‖ ^ 2 * Ej) / 2) := by positivity
  by_cases h0 : ‖zi‖ = 0 ∨ ‖zj‖ = 0
  · have hz : ‖zi‖ * ‖zj‖ * ‖b‖ = 0 := by rcases h0 with h0 | h0 <;> rw [h0] <;> ring
    linarith
  · push Not at h0
    have hi : 0 < ‖zi‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0.1)
    have hj : 0 < ‖zj‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0.2)
    have ht : 0 < ‖zi‖ / ‖zj‖ := div_pos hi hj
    have hbt := hb _ ht
    have heq : ‖zi‖ * ‖zj‖ * (c * ((‖zi‖ / ‖zj‖ * Ei + Ej / (‖zi‖ / ‖zj‖)) / 2)) =
        c * ((‖zi‖ ^ 2 * Ei + ‖zj‖ ^ 2 * Ej) / 2) := by
      field_simp
    calc (zi * star zj * b).re ≤ ‖zi‖ * ‖zj‖ * ‖b‖ := hre
      _ ≤ ‖zi‖ * ‖zj‖ * (c * ((‖zi‖ / ‖zj‖ * Ei + Ej / (‖zi‖ / ‖zj‖)) / 2)) :=
          mul_le_mul_of_nonneg_left hbt (mul_nonneg hi.le hj.le)
      _ = _ := heq

theorem gram_re_le_w {n : ℕ} (z : Fin (n + 1) → ℂ) (gs : Fin (n + 1) → WeilCompactSmoothGV1)
    (D S : ℝ) (E : Fin (n + 1) → ℝ) (hE : ∀ i, 0 ≤ E i) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hdiag : ∀ i, D * E i ≤ -(B (gs i) (gs i)).re)
    (hcross : ∀ i j, i ≠ j → ∀ t : ℝ, 0 < t →
      ‖B (gs i) (gs j)‖ ≤ c (Nat.dist i j) * ((t * E i + E j / t) / 2))
    (hrow : ∀ i : Fin (n + 1), rowSum c i ≤ S) :
    (B (packetSum z gs) (packetSum z gs)).re ≤ -(D - S) * ∑ i, ‖z i‖ ^ 2 * E i := by
  set W : Fin (n + 1) → ℝ := fun i => ‖z i‖ ^ 2 * E i with hW
  have hW0 : ∀ i, 0 ≤ W i := fun i => mul_nonneg (sq_nonneg _) (hE i)
  rw [B_packetSum, Complex.re_sum]
  simp_rw [Complex.re_sum]
  have hsplit : ∀ i : Fin (n + 1),
      (∑ j, (z i * star (z j) * B (gs i) (gs j)).re) =
        ‖z i‖ ^ 2 * (B (gs i) (gs i)).re +
        ∑ j ∈ univ.erase i, (z i * star (z j) * B (gs i) (gs j)).re := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), re_diag]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  have hdiagsum : (∑ i, ‖z i‖ ^ 2 * (B (gs i) (gs i)).re) ≤ ∑ i, -(D * W i) := by
    apply Finset.sum_le_sum
    intro i _
    have := mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg ‖z i‖)
    simp only [hW]; nlinarith
  have hoff : (∑ i, ∑ j ∈ univ.erase i, (z i * star (z j) * B (gs i) (gs j)).re) ≤
      ∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, c (Nat.dist i j) * ((W i + W j) / 2) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    have hij : i ≠ j := fun h => (Finset.mem_erase.mp hj).1 h.symm
    exact re_offdiag_le_w _ _ _ _ _ _ (hc _) (hE i) (hE j) (hcross i j hij)
  have hA : (∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, c (Nat.dist i j) * (W i / 2)) =
      ∑ i, W i / 2 * rowSum c i := by
    apply Finset.sum_congr rfl
    intro i _
    unfold rowSum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hB : (∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, c (Nat.dist i j) * (W j / 2)) =
      ∑ j, W j / 2 * rowSum c j := by
    rw [sum_erase_comm (fun i j : Fin (n + 1) => c (Nat.dist i j) * (W j / 2))]
    apply Finset.sum_congr rfl
    intro j _
    unfold rowSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Nat.dist_comm]; ring
  have hsym : (∑ i : Fin (n + 1), ∑ j ∈ univ.erase i, c (Nat.dist i j) * ((W i + W j) / 2)) =
      ∑ i, W i * rowSum c i := by
    have hsplit2 : ∀ i j : Fin (n + 1), c (Nat.dist i j) * ((W i + W j) / 2) =
        c (Nat.dist i j) * (W i / 2) + c (Nat.dist i j) * (W j / 2) := by
      intro i j; ring
    simp_rw [hsplit2, Finset.sum_add_distrib]
    rw [hA, hB, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrowsum : (∑ i, W i * rowSum c i) ≤ ∑ i, W i * S :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hW0 i)
  have hgoal : (∑ i, -(D * W i)) + ∑ i, W i * S = -(D - S) * ∑ i, W i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith [hdiagsum, hoff, hsym, hrowsum, hgoal]

/-! ### The comb -/

/-- The translates `T_{i log 2} (g i)`. -/
def combs (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (i : Fin (N + 1)) :
    WeilCompactSmoothGV1 :=
  translatePacket (g i) ((i : ℕ) * Real.log 2)

/-- The comb `Σ z i T_{i log 2} (g i)`. -/
def comb (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) :
    WeilCompactSmoothGV1 :=
  packetSum z (combs N g)

theorem combs_diag (N m : ℕ) (hm : 6 ≤ m) (g : Fin (N + 1) → WeilCompactSmoothGV1) (a : ℝ)
    (hwg : ∀ i, HalfWidthAt (g i) (hw m) a) (i : Fin (N + 1)) :
    Dm m * energy (g i).1 ≤ -(B (combs N g i) (combs N g i)).re := by
  have hs := translate_logSupportIn (g i) ((i : ℕ) * Real.log 2) (a - hw m) (a + hw m) (hwg i)
  have hh : HalfWidthAt (combs N g i) (hw m) (a + (i : ℕ) * Real.log 2) := by
    unfold combs HalfWidthAt
    convert hs using 1 <;> ring
  have h := diagonal_lower (combs N g i) (hw m) (a + (i : ℕ) * Real.log 2)
    (hw_pos m) (hw_le_1_64 m hm) hh
  unfold combs at h ⊢
  rw [translate_energy] at h
  unfold Dm
  linarith

theorem combs_cross (N m : ℕ) (hm10 : 10 ≤ m) (hmN : N + 2 ≤ m)
    (g : Fin (N + 1) → WeilCompactSmoothGV1) (a : ℝ) (hwg : ∀ i, HalfWidthAt (g i) (hw m) a)
    (i j : Fin (N + 1)) (hij : i ≠ j) (t : ℝ) (ht : 0 < t) :
    ‖B (combs N g i) (combs N g j)‖ ≤
      cgap (Nat.dist i j) * ((t * energy (g i).1 + energy (g j).1 / t) / 2) := by
  have key : ∀ i j : Fin (N + 1), (i : ℕ) < j → ∀ t : ℝ, 0 < t →
      ‖B (combs N g i) (combs N g j)‖ ≤
        cgap ((j : ℕ) - i) * ((t * energy (g i).1 + energy (g j).1 / t) / 2) := by
    intro i j hlt t ht
    have hk1 : 1 ≤ (j : ℕ) - i := by omega
    have hkN : (j : ℕ) - i ≤ N := by have := j.isLt; omega
    have hgap : (j : ℕ) * Real.log 2 - (i : ℕ) * Real.log 2 =
        (((j : ℕ) - i : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_sub hlt.le]; ring
    unfold combs
    exact comb_cross_le (g i) (g j) (hw m) a _ _ ((j : ℕ) - i) hk1 (hw_pos m)
      (hw_single_sample m N _ hkN hmN) (hw_le_1_1024 m hm10) (hwg i) (hwg j) hgap t ht
  rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j => hij (Fin.ext h)) with h | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact key i j h t ht
  · rw [Nat.dist_eq_sub_of_le_right h.le, B_hermitian, RCLike.norm_conj]
    have := key j i h t⁻¹ (inv_pos.mpr ht)
    have he : (t⁻¹ * energy (g j).1 + energy (g i).1 / t⁻¹) / 2 =
        (t * energy (g i).1 + energy (g j).1 / t) / 2 := by
      field_simp; ring
    rwa [he] at this

/-- **The explicit side of every narrow dyadic comb is nonpositive.** -/
theorem comb_arithmetic_nonpositive (N m : ℕ) (hm10 : 10 ≤ m) (hmN : N + 2 ≤ m)
    (g : Fin (N + 1) → WeilCompactSmoothGV1) (a : ℝ) (hwg : ∀ i, HalfWidthAt (g i) (hw m) a)
    (z : Fin (N + 1) → ℂ) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 (comb N g z))).re ≤ 0 := by
  change (B (comb N g z) (comb N g z)).re ≤ 0
  have h := gram_re_le_w z (combs N g) (Dm m) (2 * (Real.log 2 * (242 / 100) + (N : ℝ) / 100))
    (fun i => energy (g i).1) (fun i => energy_nonnegative (g i).1) cgap cgap_nonneg
    (combs_diag N m (by omega) g a hwg) (combs_cross N m hm10 hmN g a hwg) (rowSum_bound N)
  have hmar := margin_pos m N hm10 hmN
  have hS : 0 ≤ ∑ i, ‖z i‖ ^ 2 * energy (g i).1 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (energy_nonnegative _)
  unfold comb
  nlinarith [mul_nonneg hmar hS]

/-! ### Moments of the comb -/

theorem logLift_comb (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ)
    (t : ℝ) :
    logLift (comb N g z).1 t = ∑ i : Fin (N + 1), z i * logLift (g i).1 (t - (i : ℕ) * Real.log 2) := by
  have e : ∀ i : Fin (N + 1), logLift (g i).1 (t - (i : ℕ) * Real.log 2) =
      logLift (combs N g i).1 t := fun i =>
    (logLift_translate (g i) ((i : ℕ) * Real.log 2) t).symm
  simp only [e]
  unfold comb logLift
  rw [AEGIS.DyadicTowerBridgeV1.packetSum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mom_comb (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) (c : ℝ) :
    AEGIS.MomentKillV1.mom c (logLift (comb N g z).1) =
      ∑ i : Fin (N + 1), z i * ((Real.exp (c * ((i : ℕ) * Real.log 2)) : ℝ) : ℂ) *
        AEGIS.MomentKillV1.mom c (logLift (g i).1) := by
  have hf : logLift (comb N g z).1 =
      fun t => ∑ i : Fin (N + 1), z i * logLift (g i).1 (t - (i : ℕ) * Real.log 2) :=
    funext (logLift_comb N g z)
  rw [hf]
  unfold AEGIS.MomentKillV1.mom
  have e : (fun v => (∑ i : Fin (N + 1), z i * logLift (g i).1 (v - (i : ℕ) * Real.log 2)) *
      ((Real.exp (c * v) : ℝ) : ℂ)) = fun v => ∑ i : Fin (N + 1),
        z i * (logLift (g i).1 (v - (i : ℕ) * Real.log 2) * ((Real.exp (c * v) : ℝ) : ℂ)) := by
    funext v
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    have h : ∫ v, logLift (g i).1 (v - (i : ℕ) * Real.log 2) * ((Real.exp (c * v) : ℝ) : ℂ) =
        ((Real.exp (c * ((i : ℕ) * Real.log 2)) : ℝ) : ℂ) *
          ∫ v, logLift (g i).1 v * ((Real.exp (c * v) : ℝ) : ℂ) :=
      AEGIS.DyadicWeilAtomV1.mom_tr (logLift (g i).1) c ((i : ℕ) * Real.log 2)
    rw [h]
    ring
  · intro i _
    exact (AEGIS.DyadicWeilAtomV1.integrable_tr_mul (AEGIS.ExplicitBoundV1.logLift_continuous (g i))
      (AEGIS.ExplicitBoundV1.logLift_hasCompactSupport (g i)) c ((i : ℕ) * Real.log 2)).const_mul _

/-- **Exact moment conditions of the comb.** -/
theorem comb_moments_iff (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (z : Fin (N + 1) → ℂ) :
    WeilMomentConditionsV1 (comb N g z) ↔
      (∑ i : Fin (N + 1), z i * ((Real.exp (-(1 / 2) * ((i : ℕ) * Real.log 2)) : ℝ) : ℂ) *
          AEGIS.MomentKillV1.mom (-(1 / 2)) (logLift (g i).1)) = 0 ∧
      (∑ i : Fin (N + 1), z i * ((Real.exp ((1 / 2) * ((i : ℕ) * Real.log 2)) : ℝ) : ℂ) *
          AEGIS.MomentKillV1.mom (1 / 2) (logLift (g i).1)) = 0 := by
  rw [AEGIS.MomentBridgeRepoV1.weilMomentConditions_iff_mom, mom_comb, mom_comb]

/-- **Zero side of a moment-zero narrow dyadic comb is nonnegative.** -/
theorem comb_zero_side (N : ℕ) (g : Fin (N + 1) → WeilCompactSmoothGV1) (a : ℝ)
    (hwg : ∀ i, HalfWidthAt (g i) (hw (max 10 (N + 2))) a) (z : Fin (N + 1) → ℂ)
    (hmc : WeilMomentConditionsV1 (comb N g z)) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
      WeilZeroIndexSummandV1 (WeilAutocorrelationV1 (comb N g z)) rho).re :=
  (autocorrelation_arithmetic_nonpositive_iff_zero_nonnegative_v10 _ hmc).mp
    (comb_arithmetic_nonpositive N (max 10 (N + 2)) (le_max_left _ _) (le_max_right _ _)
      g a hwg z)

end AEGIS.DyadicCombSignV1

#print axioms AEGIS.DyadicCombSignV1.norm_logCross_le_t
#print axioms AEGIS.DyadicCombSignV1.comb_cross_le
#print axioms AEGIS.DyadicCombSignV1.gram_re_le_w
#print axioms AEGIS.DyadicCombSignV1.comb_arithmetic_nonpositive
#print axioms AEGIS.DyadicCombSignV1.comb_moments_iff
#print axioms AEGIS.DyadicCombSignV1.comb_zero_side
