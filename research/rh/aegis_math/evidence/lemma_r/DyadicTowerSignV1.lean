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

import DyadicTowerBridgeV1

/-!
# The dyadic tower without a moment condition on the mother packet

`RHDyadicTowerV13` bounds the cross terms of the tower `Σ z i T_{i log 2} g` with the moment
condition of `g`, which it uses only in `translated_arch_norm_bound` (Archimedean part, packet
width `1/32`). At the tower widths `2^{-m}`, `m ≥ 10`, a crude bound suffices: the Archimedean
kernel `e^{-u/2}/(1 - e^{-2u})` is at most `2` for `u ≥ 1/2` and the cross correlation lives on an
interval of length `4r`, so `‖arch‖ ≤ 8 r · E ≤ E / 100` (`separated_arch_norm_le`,
`gap_arch_norm_le`). Then:

* `tower_arithmetic_nonpositive_free`: `Re WeilExplicitRightSideV1 (WeilAutocorrelationV1
  (towerPacket N g z)) ≤ 0` for every `g` of half-width `2^{-m}`, `m ≥ max 10 (N+2)`, every `z`;
* `dyadic_tower_of_moments`: the zero side is nonnegative as soon as the tower itself is
  moment-zero (by `DyadicTowerBridgeV1.towerPacket_moments_iff`: `S(∓1/2) z · m∓(g) = 0`);
* `dyadic_tower_symbol`: in particular for every narrow `g`, moments arbitrary, when
  `Σ_i z i 2^{±i/2} = 0`;
* `weil_atom_zero_side`: the Weil atom `(1, -w0, 1)` (`zW`, symbol zero at `c = ±1/2`) of every
  repository test `g` of half-width `2^{-10}` has nonnegative zero side; `logLift_towerPacket_zW`
  identifies that V13 tower with `DyadicWeilAtomV1.watom (logLift g.1)` translated by `log 2`.

Same width/size quantifiers as `RHDyadicTowerV13.dyadic_tower` (`m` depends on `N`). Not RH.
-/

open Set Complex Finset MeasureTheory
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section

namespace AEGIS.DyadicTowerSignV1
open AEGIS.WeilMixedClosureV2
open AEGIS.WeilMixedAlgebraV2
open AEGIS.WeilDisjointEnergyV2
open AEGIS.WeilThreeBlockTranslatedPacketsV22
open AEGIS.WeilThreeBlockAnalyticConstantsV21
open AEGIS.WeilDiagonalKernelReductionV21
open AEGIS.WeilThreeBlockCrossPrimeV28
open AEGIS.WeilSeparatedArchBridgeV31
open AEGIS.WeilWidthArchCorrelationV25
open AEGIS.WeilLogCoordinateIsometryV21
open AEGIS.RHFourBlockPrimeEightV3
open AEGIS.RHDyadicDiagonalV13
open AEGIS.RHDyadicWindowV13
open AEGIS.RHGramExpansionV13
open AEGIS.RestrictedWeilCriterionKernelBridgeV10
open AEGIS.WeilAutocorrelationExplicitFormulaV10
open AEGIS.RHDyadicTowerV13

lemma kernel_le_two (u : ℝ) (hu : 1 / 2 ≤ u) :
    |Real.exp (-u / 2) / (1 - Real.exp (-2 * u))| ≤ 2 := by
  have h0 : 0 < Real.exp (-u / 2) := Real.exp_pos _
  have h1 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : Real.exp (-2 * u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  have hden : (1 / 2 : ℝ) ≤ 1 - Real.exp (-2 * u) := by linarith
  have hdpos : 0 < 1 - Real.exp (-2 * u) := by linarith
  rw [abs_of_nonneg (div_nonneg h0.le hdpos.le), div_le_iff₀ hdpos]
  linarith

/-- **Crude separated Archimedean bound**, no moment condition. -/
theorem separated_arch_norm_le (p q : WeilCompactSmoothGV1) (plo phi qlo qhi E : ℝ)
    (hp : LogSupportIn p plo phi) (hq : LogSupportIn q qlo qhi)
    (hgap : 1 / 2 ≤ qlo - phi) (hle : qlo - phi ≤ qhi - plo)
    (hR : ∀ u : ℝ, ‖logCrossV28 p q u‖ ≤ E) :
    ‖WeilArchimedeanIntegralV1 (mixed p q)‖ ≤ 2 * E * ((qhi - plo) - (qlo - phi)) := by
  let F : ℝ → ℂ := fun u =>
    ((Real.exp (-u / 2) / (1 - Real.exp (-2 * u)) : ℝ) : ℂ) * logCrossV28 p q (-u)
  have hlo : 0 < qlo - phi := by linarith
  have hzero (u : ℝ) (hu : u ∉ Icc (qlo - phi) (qhi - plo)) : logCrossV28 p q (-u) = 0 := by
    apply logCross_zero_outside p q plo phi qlo qhi (-u) hp hq
    by_cases hlow : u < qlo - phi
    · right
      linarith
    · have hhigh : qhi - plo < u := lt_of_not_ge (fun h => hu ⟨le_of_not_gt hlow, h⟩)
      left
      linarith
  have hFfull : (∫ u in Icc (qlo - phi) (qhi - plo), F u) = ∫ u, F u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by simp [F, hzero u hu])
  have hFpos : (∫ u in Ioi (0 : ℝ), F u) = ∫ u, F u := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have hnot : u ∉ Icc (qlo - phi) (qhi - plo) := by
      intro h
      exact hu (lt_of_lt_of_le hlo h.1)
    simp [F, hzero u hnot]
  have harch : WeilArchimedeanIntegralV1 (mixed p q) = ∫ u in Icc (qlo - phi) (qhi - plo), F u := by
    rw [separated_arch_eq_log_kernel p q plo phi qlo qhi hp hq (by linarith)]
    exact hFpos.trans hFfull.symm
  have hpoint (u : ℝ) (hu : u ∈ Icc (qlo - phi) (qhi - plo)) : ‖F u‖ ≤ 2 * E := by
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (kernel_le_two u (by linarith [hu.1])) (hR (-u)) (norm_nonneg _)
      (by norm_num)
  rw [harch]
  calc
    ‖∫ u in Icc (qlo - phi) (qhi - plo), F u‖ ≤
        2 * E * (volume.restrict (Icc (qlo - phi) (qhi - plo))).real univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards [self_mem_ae_restrict measurableSet_Icc] with u hu
      exact hpoint u hu
    _ = 2 * E * ((qhi - plo) - (qlo - phi)) := by
      simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
      rw [ENNReal.toReal_ofReal (by linarith)]

/-- The Archimedean part of a dyadic cross term at half-width `r`, no moment condition. -/
theorem gap_arch_norm_le (g : WeilCompactSmoothGV1) (r a : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hr0 : 0 < r) (hr64 : r ≤ 1 / 64) (hw : HalfWidthAt g r a) :
    ‖WeilArchimedeanIntegralV1 (mixed (translatePacket g 0) (translatePacket g (k * Real.log 2)))‖ ≤
      8 * r * energy g.1 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := Real.log_two_gt_d9
  have hkl : Real.log 2 ≤ k * Real.log 2 := by nlinarith
  have h := separated_arch_norm_le (translatePacket g 0) (translatePacket g (k * Real.log 2))
    (a - r + 0) (a + r + 0) (a - r + k * Real.log 2) (a + r + k * Real.log 2) (energy g.1)
    (translate_logSupportIn g 0 _ _ hw) (translate_logSupportIn g _ _ _ hw)
    (by linarith) (by linarith)
    (fun u => by
      rw [logCross_translate_eq_logCorrelation_v28]
      exact norm_logCorrelation_le_energy_v25 g _)
  calc _ ≤ _ := h
    _ = 8 * r * energy g.1 := by ring

/-- The cross-term ceiling of `RHDyadicWindowV13.gap_B_norm_bound`, without the moment condition,
for `r ≤ 1/1024`. -/
theorem gap_B_norm_bound_free (g : WeilCompactSmoothGV1) (r a : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hr0 : 0 < r) (hr : 2 * r ≤ 1 / (2 : ℝ) ^ (k + 1)) (hr64 : r ≤ 1 / 64)
    (hr1024 : r ≤ 1 / 1024) (hw : HalfWidthAt g r a) :
    ‖B (translatePacket g 0) (translatePacket g (k * Real.log 2))‖ ≤
      (Real.log 2 * dyadicHalf k + 1 / 100) * energy g.1 := by
  have hE := energy_nonnegative g.1
  have hc : 0 ≤ Real.log 2 * dyadicHalf k :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (dyadicHalf_pos k).le
  have hp : ‖WeilPrimeSumV1 (mixed (translatePacket g 0) (translatePacket g (k * Real.log 2)))‖ =
      Real.log 2 * dyadicHalf k * energy g.1 := by
    rw [gap_prime_sum_exact g r a k hk hr0 hr hr64 hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc hE)]
  have ha : ‖WeilArchimedeanIntegralV1 (mixed (translatePacket g 0)
      (translatePacket g (k * Real.log 2)))‖ ≤ (1 / 100 : ℝ) * energy g.1 := by
    have h8 := gap_arch_norm_le g r a k hk hr0 hr64 hw
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 100 - 8 * r) hE]
  have hz : mixed (translatePacket g 0) (translatePacket g (k * Real.log 2)) 1 = 0 := by
    simpa using gap_mixed_nat_zero g r a k hk hr64 hw 1 (by norm_num)
  unfold B WeilExplicitRightSideV1
  rw [hz, mul_zero, add_zero]
  calc
    _ ≤ ‖WeilPrimeSumV1 (mixed (translatePacket g 0) (translatePacket g (k * Real.log 2)))‖ +
        ‖WeilArchimedeanIntegralV1 (mixed (translatePacket g 0)
          (translatePacket g (k * Real.log 2)))‖ := norm_add_le _ _
    _ ≤ Real.log 2 * dyadicHalf k * energy g.1 + (1 / 100 : ℝ) * energy g.1 := by
      rw [hp]; exact add_le_add le_rfl ha
    _ = _ := by ring

theorem gap_B_norm_bound_pair_free (g : WeilCompactSmoothGV1) (r a : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hr0 : 0 < r) (hr : 2 * r ≤ 1 / (2 : ℝ) ^ (k + 1)) (hr64 : r ≤ 1 / 64)
    (hr1024 : r ≤ 1 / 1024) (hw : HalfWidthAt g r a) (d1 d2 : ℝ)
    (hgap : d2 - d1 = k * Real.log 2) :
    ‖B (translatePacket g d1) (translatePacket g d2)‖ ≤
      (Real.log 2 * dyadicHalf k + 1 / 100) * energy g.1 := by
  rw [B_translate_eq_of_gap_v3 g d1 d2 0 (k * Real.log 2) (by linarith)]
  exact gap_B_norm_bound_free g r a k hk hr0 hr hr64 hr1024 hw

theorem hw_le_1_1024 (m : ℕ) (hm : 10 ≤ m) : hw m ≤ 1 / 1024 := by
  unfold hw
  calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 10 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = 1 / 1024 := by norm_num

theorem translates_cross_free (N m : ℕ) (hm : 10 ≤ m) (hmN : N + 2 ≤ m) (g : WeilCompactSmoothGV1)
    (a : ℝ) (hwg : HalfWidthAt g (hw m) a) (i j : Fin (N + 1)) (hij : i ≠ j) :
    ‖B (translates N g i) (translates N g j)‖ ≤ cgap (Nat.dist i j) * energy g.1 := by
  have key : ∀ i j : Fin (N + 1), (i : ℕ) < j →
      ‖B (translates N g i) (translates N g j)‖ ≤ cgap ((j : ℕ) - i) * energy g.1 := by
    intro i j hlt
    have hk1 : 1 ≤ (j : ℕ) - i := by omega
    have hkN : (j : ℕ) - i ≤ N := by have := j.isLt; omega
    have hgap : (j : ℕ) * Real.log 2 - (i : ℕ) * Real.log 2 = (((j : ℕ) - i : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_sub hlt.le]; ring
    unfold translates cgap
    exact gap_B_norm_bound_pair_free g (hw m) a ((j : ℕ) - i) hk1 (hw_pos m)
      (hw_single_sample m N _ hkN hmN) (hw_le_1_64 m (by omega)) (hw_le_1_1024 m hm) hwg _ _ hgap
  rcases lt_or_gt_of_ne (fun h : (i : ℕ) = j => hij (Fin.ext h)) with h | h
  · rw [Nat.dist_eq_sub_of_le h.le]
    exact key i j h
  · rw [Nat.dist_eq_sub_of_le_right h.le, B_hermitian, RCLike.norm_conj]
    exact key j i h

theorem tower_coercive_free (N m : ℕ) (hm10 : 10 ≤ m) (hmN : N + 2 ≤ m)
    (g : WeilCompactSmoothGV1) (a : ℝ) (hwg : HalfWidthAt g (hw m) a) (z : Fin (N + 1) → ℂ) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 (towerPacket N g z))).re ≤
      -(Dm m - 2 * (Real.log 2 * (242 / 100) + (N : ℝ) / 100)) * energy g.1 * ∑ i, ‖z i‖ ^ 2 := by
  change (B (towerPacket N g z) (towerPacket N g z)).re ≤ _
  unfold towerPacket
  exact gram_re_le z (translates N g) (Dm m) (energy g.1) _ (energy_nonnegative g.1)
    cgap cgap_nonneg (translates_diag N m (by omega) g a hwg)
    (translates_cross_free N m hm10 hmN g a hwg) (rowSum_bound N)

/-- **Explicit side of the dyadic tower is nonpositive for every narrow mother packet.** -/
theorem tower_arithmetic_nonpositive_free (N m : ℕ) (hm10 : 10 ≤ m) (hmN : N + 2 ≤ m)
    (g : WeilCompactSmoothGV1) (a : ℝ) (hwg : HalfWidthAt g (hw m) a) (z : Fin (N + 1) → ℂ) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 (towerPacket N g z))).re ≤ 0 := by
  have h := tower_coercive_free N m hm10 hmN g a hwg z
  have hmar := margin_pos m N hm10 hmN
  have hE := energy_nonnegative g.1
  have hS : 0 ≤ ∑ i, ‖z i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg hmar hE) hS]

/-- **Dyadic tower, zero side**: nonnegative whenever the tower is moment-zero. -/
theorem dyadic_tower_of_moments (N : ℕ) (g : WeilCompactSmoothGV1) (a : ℝ)
    (hwg : HalfWidthAt g (hw (max 10 (N + 2))) a) (z : Fin (N + 1) → ℂ)
    (hmt : WeilMomentConditionsV1 (towerPacket N g z)) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
      WeilZeroIndexSummandV1 (WeilAutocorrelationV1 (towerPacket N g z)) rho).re :=
  (autocorrelation_arithmetic_nonpositive_iff_zero_nonnegative_v10 _ hmt).mp
    (tower_arithmetic_nonpositive_free N (max 10 (N + 2)) (le_max_left _ _) (le_max_right _ _)
      g a hwg z)

/-- **Dyadic tower with vanishing symbol**: for every `N` there is a half-width `2^{-m}` at which
the zero side is nonnegative on `Σ z i T_{i log 2} g` for every packet `g` of that half-width,
moments arbitrary, and every `z` with `Σ z i 2^{i/2} = Σ z i 2^{-i/2} = 0`. -/
theorem dyadic_tower_symbol (N : ℕ) :
    ∃ m : ℕ, ∀ (g : WeilCompactSmoothGV1) (a : ℝ), HalfWidthAt g (hw m) a →
      ∀ z : Fin (N + 1) → ℂ, AEGIS.DyadicTowerBridgeV1.S (1 / 2) z = 0 →
        AEGIS.DyadicTowerBridgeV1.S (-(1 / 2)) z = 0 →
        0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
              WeilZeroIndexSummandV1 (WeilAutocorrelationV1 (towerPacket N g z)) rho).re :=
  ⟨max 10 (N + 2), fun g a hwg z hp hm => dyadic_tower_of_moments N g a hwg z
    (AEGIS.DyadicTowerBridgeV1.towerPacket_moments_of_symbol N g z hp hm)⟩

/-! ### The Weil atom as a V13 tower -/

/-- The coefficients `(1, -w0, 1)` of the Weil atom. -/
noncomputable def zW : Fin (2 + 1) → ℂ := ![1, -((AEGIS.DyadicWeilAtomV1.w0 : ℝ) : ℂ), 1]

theorem symbol_zW_half : AEGIS.DyadicTowerBridgeV1.S (1 / 2) zW = 0 := by
  have hr : Real.exp ((1 / 2) * (((1 : Fin (2 + 1)) : ℕ) * Real.log 2)) = AEGIS.DyadicWeilAtomV1.r := by
    unfold AEGIS.DyadicWeilAtomV1.r; congr 1; simp; ring
  have hr2 : Real.exp ((1 / 2) * (((2 : Fin (2 + 1)) : ℕ) * Real.log 2)) =
      AEGIS.DyadicWeilAtomV1.r * AEGIS.DyadicWeilAtomV1.r := by
    unfold AEGIS.DyadicWeilAtomV1.r; rw [← Real.exp_add]; congr 1; simp
  have hrq := AEGIS.DyadicWeilAtomV1.rq
  unfold AEGIS.DyadicTowerBridgeV1.S
  rw [Fin.sum_univ_three, hr, hr2]
  simp only [zW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul, AEGIS.DyadicWeilAtomV1.w0]
  have : (1 : ℂ) + -((AEGIS.DyadicWeilAtomV1.r + AEGIS.DyadicWeilAtomV1.q : ℝ) : ℂ) *
      (AEGIS.DyadicWeilAtomV1.r : ℂ) + ((AEGIS.DyadicWeilAtomV1.r * AEGIS.DyadicWeilAtomV1.r : ℝ) : ℂ) =
      ((1 - AEGIS.DyadicWeilAtomV1.r * AEGIS.DyadicWeilAtomV1.q : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, hrq, sub_self, Complex.ofReal_zero]

theorem symbol_zW_neg_half : AEGIS.DyadicTowerBridgeV1.S (-(1 / 2)) zW = 0 := by
  have hq : Real.exp ((-(1 / 2)) * (((1 : Fin (2 + 1)) : ℕ) * Real.log 2)) = AEGIS.DyadicWeilAtomV1.q := by
    unfold AEGIS.DyadicWeilAtomV1.q; congr 1; simp; ring
  have hq2 : Real.exp ((-(1 / 2)) * (((2 : Fin (2 + 1)) : ℕ) * Real.log 2)) =
      AEGIS.DyadicWeilAtomV1.q * AEGIS.DyadicWeilAtomV1.q := by
    unfold AEGIS.DyadicWeilAtomV1.q; rw [← Real.exp_add]; congr 1; simp; ring
  have hrq := AEGIS.DyadicWeilAtomV1.rq
  unfold AEGIS.DyadicTowerBridgeV1.S
  rw [Fin.sum_univ_three, hq, hq2]
  simp only [zW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero,
    Real.exp_zero, Complex.ofReal_one, one_mul, AEGIS.DyadicWeilAtomV1.w0]
  have : (1 : ℂ) + -((AEGIS.DyadicWeilAtomV1.r + AEGIS.DyadicWeilAtomV1.q : ℝ) : ℂ) *
      (AEGIS.DyadicWeilAtomV1.q : ℂ) + ((AEGIS.DyadicWeilAtomV1.q * AEGIS.DyadicWeilAtomV1.q : ℝ) : ℂ) =
      ((1 - AEGIS.DyadicWeilAtomV1.r * AEGIS.DyadicWeilAtomV1.q : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, hrq, sub_self, Complex.ofReal_zero]

/-- The V13 tower with coefficients `zW` is the Weil atom of `logLift g`, translated by `log 2`. -/
theorem logLift_towerPacket_zW (g : WeilCompactSmoothGV1) (t : ℝ) :
    logLift (towerPacket 2 g zW).1 t =
      AEGIS.DyadicWeilAtomV1.watom (logLift g.1) (t - Real.log 2) := by
  rw [AEGIS.DyadicTowerBridgeV1.logLift_towerPacket, Fin.sum_univ_three]
  unfold AEGIS.DyadicWeilAtomV1.watom
  simp only [zW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, one_mul]
  have h1 : (((1 : Fin (2 + 1)) : ℕ) : ℝ) = 1 := by simp
  have h2 : (((2 : Fin (2 + 1)) : ℕ) : ℝ) = 2 := by simp
  rw [h1, h2, one_mul, sub_add_cancel, show t - 2 * Real.log 2 = t - Real.log 2 - Real.log 2 by ring]
  ring

/-- **The Weil atom of a narrow packet**: for every repository test `g` of half-width `2^{-10}`,
moments arbitrary, the zero side of the Weil atom `(1, -w0, 1)` of `g` is nonnegative. -/
theorem weil_atom_zero_side (g : WeilCompactSmoothGV1) (a : ℝ) (hwg : HalfWidthAt g (hw 10) a) :
    0 ≤ (∑' rho : RiemannNontrivialZeroIndexV2,
      WeilZeroIndexSummandV1 (WeilAutocorrelationV1 (towerPacket 2 g zW)) rho).re :=
  dyadic_tower_of_moments 2 g a hwg zW
    (AEGIS.DyadicTowerBridgeV1.towerPacket_moments_of_symbol 2 g zW symbol_zW_half
      symbol_zW_neg_half)

end AEGIS.DyadicTowerSignV1

#print axioms AEGIS.DyadicTowerSignV1.separated_arch_norm_le
#print axioms AEGIS.DyadicTowerSignV1.gap_B_norm_bound_free
#print axioms AEGIS.DyadicTowerSignV1.tower_arithmetic_nonpositive_free
#print axioms AEGIS.DyadicTowerSignV1.dyadic_tower_of_moments
#print axioms AEGIS.DyadicTowerSignV1.dyadic_tower_symbol
#print axioms AEGIS.DyadicTowerSignV1.logLift_towerPacket_zW
#print axioms AEGIS.DyadicTowerSignV1.weil_atom_zero_side
