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

import RHCanonicalPrimePayV1
import RHCanonicalSeparatedArchV1
import Mathlib.Algebra.Order.Chebyshev

/-!
# The canonical route fails for every nonzero packet with `1/8 ≤ L < (log 3)/2`

For such windows only `m = 2` contributes to the prime sum, so
`P = log 2 · Re (F 2 + F (1/2) / 2)` with `F` the autocorrelation of `g`.
Pointwise AM–GM gives `|F x| ≤ (1/x + 1)/2 · energy g`, hence
`P ≥ −(3/2) log 2 · energy g`. Every point lies in at most two macro supports,
so `energy g ≤ 2E`. With `L ≥ 1/8` there are at least two macros, and
`RHCanonicalPrimePayV1` turns the route condition into `P ≤ −(1193/350) E`.
Since `3 log 2 < 1193/350`, this forces `E = 0`, hence `g = 0`.

This refutes only the canonical route on these windows. It says nothing
against the Weil sign itself, does not prove RH, and does not close 13/8.
-/

open Set MeasureTheory Complex
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalSmallWindowV1

open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalNearArchBudgetV1

theorem pos_and_log_mem {f : ℝ → ℂ} (hpos : tsupport f ⊆ Ioi 0) {a b : ℝ}
    (hs : tsupport (fun t => ((Real.exp (t / 2) : ℝ) : ℂ) * f (Real.exp t)) ⊆ Icc a b)
    {x : ℝ} (hx : f x ≠ 0) : 0 < x ∧ Real.log x ∈ Icc a b := by
  have hx0 : 0 < x := hpos (subset_tsupport f hx)
  refine ⟨hx0, hs (subset_tsupport _ ?_)⟩
  simp only [Function.mem_support, Real.exp_log hx0]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hx

variable {L : ℝ} {g : WeilCompactSmoothGV1}

theorem g_window (d : FineLocalization L g) {x : ℝ} (hx : g.1 x ≠ 0) :
    0 < x ∧ Real.exp (-L) ≤ x ∧ x ≤ Real.exp L := by
  have hs : tsupport (AEGIS.RHKreinFactorV13.lift g.1) ⊆ Icc (-L) L := by
    rw [d.potential_factor]
    exact (AEGIS.RHLocalKreinPartitionV1.kreinAtom_support _).trans d.potential_support
  obtain ⟨h0, h1, h2⟩ := pos_and_log_mem g.2.2.2 hs hx
  refine ⟨h0, ?_, ?_⟩
  · calc Real.exp (-L) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr h1
      _ = x := Real.exp_log h0
  · calc x = Real.exp (Real.log x) := (Real.exp_log h0).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr h2

/-- The autocorrelation vanishes outside `[exp (-2L), exp (2L)]`. -/
theorem autocorr_window (d : FineLocalization L g) {x : ℝ} (hx : WeilAutocorrelationV1 g x ≠ 0) :
    Real.exp (-(2 * L)) ≤ x ∧ x ≤ Real.exp (2 * L) := by
  by_contra hw
  apply hx
  unfold WeilAutocorrelationV1
  have hz : ∀ y, g.1 (x * y) * (starRingEnd ℂ) (g.1 y) = 0 := by
    intro y
    by_contra hne
    have h1 : g.1 (x * y) ≠ 0 := left_ne_zero_of_mul hne
    have h2 : g.1 y ≠ 0 := by
      intro h0; apply hne; simp [h0]
    obtain ⟨hxy0, hxy1, hxy2⟩ := g_window d h1
    obtain ⟨hy0, hy1, hy2⟩ := g_window d h2
    apply hw
    have ha := Real.exp_pos L
    have hb := Real.exp_pos (-L)
    have hab : Real.exp L * Real.exp (-L) = 1 := by
      rw [← Real.exp_add]; simp
    have h2L : Real.exp (2 * L) = Real.exp L * Real.exp L := by
      rw [← Real.exp_add]; ring_nf
    have hm2L : Real.exp (-(2 * L)) = Real.exp (-L) * Real.exp (-L) := by
      rw [← Real.exp_add]; ring_nf
    have hx0 : 0 < x := by
      by_contra hneg
      push Not at hneg
      nlinarith
    rw [h2L, hm2L]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hy2 hx0.le]
    · nlinarith [mul_le_mul_of_nonneg_left hy1 hx0.le]
  simp [hz]

/-- For `2L < log 3` only `m = 2` survives in the prime sum. -/
theorem prime_sum_eq (d : FineLocalization L g) (hL : 2 * L < Real.log 3) :
    WeilPrimeSumV1 (WeilAutocorrelationV1 g) =
      ((Real.log 2 : ℝ) : ℂ) * (WeilAutocorrelationV1 g 2 +
        (1 / 2 : ℂ) * WeilAutocorrelationV1 g (2⁻¹)) := by
  have h3 : Real.exp (2 * L) < 3 := by
    calc Real.exp (2 * L) < Real.exp (Real.log 3) := Real.exp_lt_exp.mpr hL
      _ = 3 := Real.exp_log (by norm_num)
  unfold WeilPrimeSumV1
  rw [tsum_eq_single 1]
  · simp only [WeilPrimeTermV1]
    rw [show (1 + 1 : ℕ) = 2 from rfl, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  · intro n hn
    simp only [WeilPrimeTermV1]
    rcases n with _ | n
    · simp [ArithmeticFunction.vonMangoldt_apply_one]
    · have hn0 : n ≠ 0 := by omega
      have hm3 : (3 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ) := by
        have : 3 ≤ n + 1 + 1 := by omega
        exact_mod_cast this
      have hm : Real.exp (2 * L) < ((n + 1 + 1 : ℕ) : ℝ) := by linarith
      have hpos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by linarith
      have hF1 : WeilAutocorrelationV1 g ((n + 1 + 1 : ℕ) : ℝ) = 0 := by
        by_contra h
        have := (autocorr_window d h).2
        linarith
      have hF2 : WeilAutocorrelationV1 g (((n + 1 + 1 : ℕ) : ℝ))⁻¹ = 0 := by
        by_contra h
        have h1 := (autocorr_window d h).1
        have h2 := (le_inv_comm₀ (Real.exp_pos _) hpos).1 h1
        rw [Real.exp_neg, inv_inv] at h2
        linarith
      rw [hF1, hF2]
      simp

theorem sq_norm_comp_integrable (x : ℝ) (hx : x ≠ 0) :
    Integrable (fun y => ‖g.1 (x * y)‖ ^ 2) :=
  (AEGIS.RHCanonicalPrimePayV1.sq_norm_integrable g).comp_mul_left' hx

theorem energy_eq_Ioi : ∫ y in Ioi (0 : ℝ), ‖g.1 y‖ ^ 2 = energy g.1 := by
  unfold energy
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have : g.1 y = 0 := by
    by_contra h
    exact hy (g.2.2.2 (subset_tsupport _ h))
  simp [this]

/-- Pointwise AM–GM: `‖F x‖ ≤ (1/x + 1)/2 · energy g`. -/
theorem autocorr_norm_le {x : ℝ} (hx : 0 < x) :
    ‖WeilAutocorrelationV1 g x‖ ≤ (x⁻¹ + 1) / 2 * energy g.1 := by
  have hA := sq_norm_comp_integrable (g := g) x hx.ne'
  have hB := AEGIS.RHCanonicalPrimePayV1.sq_norm_integrable g
  have hb : Integrable (fun y => (‖g.1 (x * y)‖ ^ 2 + ‖g.1 y‖ ^ 2) / 2) :=
    (hA.add hB).div_const 2
  unfold WeilAutocorrelationV1
  calc ‖∫ y in Ioi (0 : ℝ), g.1 (x * y) * star (g.1 y)‖
      ≤ ∫ y in Ioi (0 : ℝ), (‖g.1 (x * y)‖ ^ 2 + ‖g.1 y‖ ^ 2) / 2 := by
        apply norm_integral_le_of_norm_le hb.integrableOn
        refine Filter.Eventually.of_forall fun y => ?_
        have hs : ‖star (g.1 y)‖ = ‖g.1 y‖ := norm_star _
        rw [norm_mul, hs]
        nlinarith [sq_nonneg (‖g.1 (x * y)‖ - ‖g.1 y‖)]
    _ = ((∫ y in Ioi (0 : ℝ), ‖g.1 (x * y)‖ ^ 2) + ∫ y in Ioi (0 : ℝ), ‖g.1 y‖ ^ 2) / 2 := by
        rw [integral_div, integral_add hA.integrableOn hB.integrableOn]
    _ = (x⁻¹ + 1) / 2 * energy g.1 := by
        rw [integral_comp_mul_left_Ioi (fun y => ‖g.1 y‖ ^ 2) 0 hx, mul_zero, energy_eq_Ioi,
          smul_eq_mul]
        ring

/-- `P ≥ −(3/2) log 2 · energy g` when `2L < log 3`. -/
theorem prime_lower (d : FineLocalization L g) (hL : 2 * L < Real.log 3) :
    -(3 / 2 * Real.log 2) * energy g.1 ≤ (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re := by
  rw [prime_sum_eq d hL, Complex.re_ofReal_mul]
  set z := WeilAutocorrelationV1 g 2 + (1 / 2 : ℂ) * WeilAutocorrelationV1 g (2⁻¹)
  have h2 := autocorr_norm_le (g := g) (x := 2) (by norm_num)
  have hh := autocorr_norm_le (g := g) (x := 2⁻¹) (by norm_num)
  have hz : ‖z‖ ≤ 3 / 2 * energy g.1 := by
    calc ‖z‖ ≤ ‖WeilAutocorrelationV1 g 2‖ + ‖(1 / 2 : ℂ) * WeilAutocorrelationV1 g (2⁻¹)‖ :=
          norm_add_le _ _
      _ = ‖WeilAutocorrelationV1 g 2‖ + 1 / 2 * ‖WeilAutocorrelationV1 g (2⁻¹)‖ := by
          rw [norm_mul]; norm_num
      _ ≤ 3 / 2 * energy g.1 := by
          norm_num at h2 hh
          linarith
  have hre : -‖z‖ ≤ z.re := by
    have := Complex.abs_re_le_norm z
    linarith [abs_le.mp this]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

theorem macro_log_mem (d : FineLocalization L g) (b : Fin (d.n / 64 + 1)) {x : ℝ}
    (hx : (macroPackets d b).1 x ≠ 0) :
    Real.log x ∈ Icc (AEGIS.RHCanonicalSeparatedArchV1.macroLeft d b)
      (AEGIS.RHCanonicalSeparatedArchV1.macroRight d b) :=
  (pos_and_log_mem (macroPackets d b).2.2.2
    (AEGIS.RHCanonicalSeparatedArchV1.macro_log_support d b) hx).2

/-- Two macros active at the same point are adjacent. -/
theorem active_close (d : FineLocalization L g) {b c : Fin (d.n / 64 + 1)} {x : ℝ}
    (hb : (macroPackets d b).1 x ≠ 0) (hc : (macroPackets d c).1 x ≠ 0) :
    c.val ≤ b.val + 1 := by
  have h1 := macro_log_mem d b hb
  have h2 := macro_log_mem d c hc
  simp only [AEGIS.RHCanonicalSeparatedArchV1.macroLeft,
    AEGIS.RHCanonicalSeparatedArchV1.macroRight, mem_Icc] at h1 h2
  have : (c.val : ℝ) < b.val + 2 := by linarith
  have : c.val < b.val + 2 := by exact_mod_cast this
  omega

theorem active_card_le (d : FineLocalization L g) (x : ℝ) :
    (Finset.univ.filter (fun b : Fin (d.n / 64 + 1) => (macroPackets d b).1 x ≠ 0)).card ≤ 2 := by
  classical
  set S := Finset.univ.filter (fun b : Fin (d.n / 64 + 1) => (macroPackets d b).1 x ≠ 0)
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · have hb0 := S.min'_mem h
    have hsub : S.map Fin.valEmbedding ⊆ Finset.Icc (S.min' h).val ((S.min' h).val + 1) := by
      intro k hk
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hk
      have hle : S.min' h ≤ c := S.min'_le c hc
      have h1 := active_close d (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp hc).2
      simp only [Finset.mem_Icc, Fin.valEmbedding_apply]
      exact ⟨hle, h1⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_map, Nat.card_Icc] at this
    omega

theorem pointwise_le (d : FineLocalization L g) (x : ℝ) :
    ‖g.1 x‖ ^ 2 ≤ 2 * ∑ b, ‖(macroPackets d b).1 x‖ ^ 2 := by
  classical
  have hg : g.1 x = ∑ b, (macroPackets d b).1 x := by
    have h := congrArg (fun p : WeilCompactSmoothGV1 => p.1 x) (macro_reconstruct d)
    simpa only [AEGIS.RHCanonicalKreinPrimitivesV1.packetSum_one_apply] using h
  set S := Finset.univ.filter (fun b : Fin (d.n / 64 + 1) => (macroPackets d b).1 x ≠ 0)
  have hsum : ∑ b, (macroPackets d b).1 x = ∑ b ∈ S, (macroPackets d b).1 x :=
    (Finset.sum_filter_ne_zero _).symm
  have hcard := active_card_le d x
  have hn : ‖∑ b ∈ S, (macroPackets d b).1 x‖ ≤ ∑ b ∈ S, ‖(macroPackets d b).1 x‖ :=
    norm_sum_le _ _
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun b => ‖(macroPackets d b).1 x‖)
  have hsub : ∑ b ∈ S, ‖(macroPackets d b).1 x‖ ^ 2 ≤ ∑ b, ‖(macroPackets d b).1 x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  have hnn : 0 ≤ ∑ b ∈ S, ‖(macroPackets d b).1 x‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcardR : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [hg, hsum]
  calc ‖∑ b ∈ S, (macroPackets d b).1 x‖ ^ 2
      ≤ (∑ b ∈ S, ‖(macroPackets d b).1 x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ ≤ S.card * ∑ b ∈ S, ‖(macroPackets d b).1 x‖ ^ 2 := hcs
    _ ≤ 2 * ∑ b ∈ S, ‖(macroPackets d b).1 x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcardR hnn
    _ ≤ 2 * ∑ b, ‖(macroPackets d b).1 x‖ ^ 2 := by linarith

/-- Every point lies in at most two macros, so `energy g ≤ 2E`. -/
theorem energy_le_two_macroEnergy (d : FineLocalization L g) :
    energy g.1 ≤ 2 * macroEnergy d := by
  have hint : ∀ b : Fin (d.n / 64 + 1),
      Integrable (fun x => ‖(macroPackets d b).1 x‖ ^ 2) :=
    fun b => AEGIS.RHCanonicalPrimePayV1.sq_norm_integrable _
  unfold macroEnergy energy
  calc ∫ x, ‖g.1 x‖ ^ 2 ≤ ∫ x, 2 * ∑ b, ‖(macroPackets d b).1 x‖ ^ 2 :=
        integral_mono (AEGIS.RHCanonicalPrimePayV1.sq_norm_integrable g)
          ((integrable_finsetSum _ fun b _ => hint b).const_mul 2) (fun x => pointwise_le d x)
    _ = 2 * ∑ b, ∫ x, ‖(macroPackets d b).1 x‖ ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun b _ => hint b]

/-- `L ≥ 1/8` forces at least 65 fine atoms, hence at least two macros. -/
theorem two_macros (d : FineLocalization L g) (hL : 1 / 8 ≤ L) : 1 ≤ d.n / 64 := by
  have hLmem : L ∈ Icc (-L) L := ⟨by linarith, le_rfl⟩
  have hsum := d.partition L hLmem
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [hsum]; exact one_ne_zero)
  have hmem := d.cutoff_support_open i (subset_tsupport _ hi)
  rw [d.center_eq_grid i] at hmem
  simp only [AEGIS.RHRegularFinePartitionV1.gridCenter, mem_Ioo] at hmem
  have h63 : (63 : ℝ) < (i.val : ℝ) := by linarith [hmem.2]
  have : 63 < i.val := by exact_mod_cast h63
  have := i.isLt
  omega

theorem energy_pos_of_ne (f : WeilCompactSmoothGV1) (hf : f.1 ≠ 0) : 0 < energy f.1 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
  have hc : Continuous f.1 := f.2.1.continuous
  unfold energy
  have hcs : HasCompactSupport (fun t => ‖f.1 t‖ ^ 2) :=
    f.2.2.1.norm.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x)
    (hc.norm.pow 2) hcs (fun t => by positivity) ?_
  simpa using hx

/-- **Main result.** For `1/8 ≤ L` and `2L < log 3`, the canonical route
condition fails for every nonzero packet. -/
theorem canonical_route_fails_small_window (d : FineLocalization L g)
    (hL1 : 1 / 8 ≤ L) (hL2 : 2 * L < Real.log 3) (hg : g.1 ≠ 0) :
    ¬ ((WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + (24 / 7 : ℝ) * macroEnergy d +
        macroDiagonalReserve d ≤
          macroEndpointReserve d + (1 / 200 : ℝ) * macroNearPairEnergy d) := by
  intro h
  have hP := AEGIS.RHCanonicalPrimePayV1.route_condition_forces_prime_bound d
    (two_macros d hL1) h
  have hlow := prime_lower d hL2
  have hE := energy_le_two_macroEnergy d
  have hpos := energy_pos_of_ne g hg
  have hlog := Real.log_two_lt_d9
  have hlog0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end AEGIS.RHCanonicalSmallWindowV1

#print axioms AEGIS.RHCanonicalSmallWindowV1.prime_sum_eq
#print axioms AEGIS.RHCanonicalSmallWindowV1.autocorr_norm_le
#print axioms AEGIS.RHCanonicalSmallWindowV1.energy_le_two_macroEnergy
#print axioms AEGIS.RHCanonicalSmallWindowV1.two_macros
#print axioms AEGIS.RHCanonicalSmallWindowV1.canonical_route_fails_small_window
