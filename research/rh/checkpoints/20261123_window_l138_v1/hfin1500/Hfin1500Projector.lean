import Hfin1500ArchiveBinding
import CvSAtomInversionV1

open Finset
open scoped BigOperators ComplexConjugate
open AEGIS.CvSAtomInversionV1 AEGIS.CvSMomentBasisV1
open AEGIS.CvSCrossCertV1 AEGIS.CvSLowBlockMatrixV1 AEGIS.CvSGramTail2V1

namespace AEGIS.Hfin1500Binding

noncomputable section

set_option exponentiation.threshold 600
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem weight_eq (m : ℤ) (i : Fin 719) :
    weight i m =
      -(1 / 4) * (if m = center i - 1 then 1 else 0) +
      (1 / 2) * (if m = center i then 1 else 0) -
      (1 / 4) * (if m = center i + 1 then 1 else 0) := by
  unfold weight sinSqWeight
  simp only [sinSqSupport, mem_insert, mem_singleton]
  split_ifs <;> first | omega | norm_num

/-- Invert the three-point stencil on the subspace with the two moments zero. -/
theorem inverse_weights (x : ℤ → ℂ) (h0 : ∑ k ∈ freq, x k = 0)
    (h1 : ∑ k ∈ freq, (k : ℂ) * x k = 0) {m : ℤ} (hm : m ∈ freq) :
    ∑ i : Fin 719, alpha 360 x (i.val + 1) * weight i m = x m := by
  have hr (f : ℤ → ℂ) : (∑ n ∈ freq, f n) = ∑ j ∈ range 721, f ((j : ℤ) - 360) :=
    sum_Icc_eq_range 360 f
  have c0 : ∑ j ∈ range 721, x ((j : ℤ) - 360) = 0 :=
    (hr x).symm.trans h0
  have c1 : ∑ j ∈ range 721, (j : ℂ) * x ((j : ℤ) - 360) = 0 := by
    have e : (∑ j ∈ range 721, (j : ℂ) * x ((j : ℤ) - 360)) =
        ∑ k ∈ freq, ((k : ℂ) + 360) * x k := by
      rw [hr (fun k => ((k : ℂ) + 360) * x k)]
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [e]
    simp only [add_mul, sum_add_distrib, h1, zero_add]
    rw [← mul_sum, h0, mul_zero]
  have ha0 : alpha 360 x 0 = 0 := by simp [alpha, dsum_zero]
  have ha1 : alpha 360 x 720 = 0 := by
    simp only [alpha]
    rw [dsum_end]
    push_cast at c0 c1 ⊢
    rw [c0, c1]
    ring
  have ha2 : alpha 360 x 721 = 0 := by
    simp only [alpha, show (721 : ℕ) = 720 + 1 by decide]
    rw [dsum_succ, dsum_end]
    push_cast at c0 c1 ⊢
    rw [c0, c1]
    ring
  have hmF := mem_Icc.mp hm
  set p0 := (m + 360).toNat with hp0
  have hp0' : (p0 : ℤ) = m + 360 := by omega
  let E : ℕ → ℂ := fun p => if (p : ℤ) = m + 360 then 1 else 0
  have hs := shift_sum (alpha 360 x) E 719 ha0 ha1 ha2
  have lhs : (∑ i : Fin 719, alpha 360 x (i.val + 1) * weight i m) =
      ∑ i ∈ range 719, alpha 360 x (i + 1) *
        (-(1 / 4) * E i + (1 / 2) * E (i + 1) - (1 / 4) * E (i + 2)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => alpha 360 x (i + 1) *
      (-(1 / 4) * E i + (1 / 2) * E (i + 1) - (1 / 4) * E (i + 2))) 719]
    apply sum_congr rfl
    intro i _
    rw [weight_eq m i]
    have c₁ : (m = center i - 1) ↔ ((i.val : ℤ) = m + 360) := by simp only [center]; omega
    have c₂ : (m = center i) ↔ (((i.val + 1 : ℕ) : ℤ) = m + 360) := by simp only [center]; omega
    have c₃ : (m = center i + 1) ↔ (((i.val + 2 : ℕ) : ℤ) = m + 360) := by simp only [center]; omega
    simp only [E, c₁, c₂, c₃]
  rw [lhs, hs]
  rw [sum_eq_single p0]
  · simp only [E, if_pos hp0', mul_one]
    rcases Nat.eq_zero_or_pos p0 with h | h
    · rw [h]
      have hm' : m = -360 := by omega
      simp [alpha, dsum, hm']
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, p0 = p + 1 := ⟨p0 - 1, by omega⟩
      rw [hp]
      have hs' := dsum_second (fun j : ℕ => x ((j : ℤ) - ((360 : ℕ) : ℤ))) p
      simp only [alpha, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by ring]
      have hx : x (((p + 1 : ℕ) : ℤ) - ((360 : ℕ) : ℤ)) = x m := by congr 1; omega
      rw [← hx]
      linear_combination hs'
  · intro p _ hp
    have hn : ¬ ((p : ℤ) = m + 360) := fun h => hp (by omega)
    simp only [E, if_neg hn, mul_zero]
  · intro h
    exfalso
    apply h
    rw [mem_range]
    omega

private theorem odd_freq (f : ℤ → ℂ) (hf : ∀ n, f (-n) = -f n) :
    ∑ n ∈ freq, f n = 0 := by
  have e : ∑ n ∈ freq, f n = ∑ n ∈ freq, f (-n) := by
    refine sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [freq, mem_Icc] at hn ⊢; omega
    · intro n hn; simp only [freq, mem_Icc] at hn ⊢; omega
    · intro n _; simp
    · intro n _; simp
    · intro n _; simp
  simp_rw [hf, sum_neg_distrib] at e
  linear_combination e / 2

/-- Exact multiplier in `lowCoeff`. -/
def mode (n : ℤ) : ℝ := -(2 * Real.pi * n / (13 / 8)) ^ 2 - 1 / 4

theorem mode_neg (n : ℤ) : mode n < 0 := by
  unfold mode
  nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) / (13 / 8))]

theorem mode_even (n : ℤ) : mode (-n) = mode n := by
  unfold mode
  push_cast
  ring

/-- Integer `phi` and `g1` from gen_rr_gram2_probe.py, with pL=13, qL=8. -/
def archivePhi (n : ℤ) : ℤ := -(16 * 8 ^ 2 * 11651972255721781414236 * n * n + 13 ^ 2 * 2 ^ 70)

def archiveG0 (n : ℤ) : ℤ := (13 ^ 2 * 2 ^ 172) / archivePhi n

def g0 (n : ℤ) : ℝ := 1 / mode n

def t0 (n : ℤ) : ℝ := (archiveG0 n : ℝ) / 2 ^ 100

def g1 (n : ℤ) : ℝ := n * g0 n

def t1 (n : ℤ) : ℝ := n * t0 n

private theorem t0_nonpos (n : ℤ) : t0 n ≤ 0 := by
  unfold t0
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  have h : (0 : ℤ) ≤ 16 * 8 ^ 2 * 11651972255721781414236 * n * n + 13 ^ 2 * 2 ^ 70 := by
    rw [show (16 * 8 ^ 2 * 11651972255721781414236 * n * n : ℤ) =
      (16 * 8 ^ 2 * 11651972255721781414236) * (n*n) by ring]
    exact add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg n)) (by positivity)
  unfold archiveG0 archivePhi
  rw [Int.ediv_neg]
  exact_mod_cast neg_nonpos.mpr (Int.ediv_nonneg (by positivity) h)

private theorem t0_even (n : ℤ) : t0 (-n) = t0 n := by
  have h : archivePhi (-n) = archivePhi n := by unfold archivePhi; ring
  simp only [t0, archiveG0, h]

private theorem t0_strict_at_zero : t0 0 < 0 := by
  norm_num [t0, archiveG0, archivePhi]

private theorem t0_strict_at_one : t0 1 < 0 := by
  norm_num [t0, archiveG0, archivePhi]

def dot (y z : ℤ → ℂ) : ℂ := ∑ n ∈ freq, y n * z n

def D0 : ℝ := ∑ n ∈ freq, t0 n * g0 n

def D1 : ℝ := ∑ n ∈ freq, t1 n * g1 n

private theorem term_nonneg (n : ℤ) : 0 ≤ t0 n * g0 n :=
  mul_nonneg_of_nonpos_of_nonpos (t0_nonpos n) (one_div_nonpos.mpr (mode_neg n).le)

theorem D0_pos : 0 < D0 := by
  unfold D0
  apply Finset.sum_pos' (fun n _ => term_nonneg n)
  exact ⟨0, by simp [freq], mul_pos_of_neg_of_neg t0_strict_at_zero
    (one_div_neg.mpr (mode_neg _))⟩

theorem D1_pos : 0 < D1 := by
  unfold D1
  apply Finset.sum_pos'
  · intro n _
    unfold t1 g1
    rw [show ((n : ℝ) * t0 n) * ((n : ℝ) * g0 n) = (n : ℝ)^2 * (t0 n * g0 n) by ring]
    exact mul_nonneg (sq_nonneg _) (term_nonneg n)
  · exact ⟨1, by simp [freq], by
      simp only [t1, g1, Int.cast_one, one_mul]
      exact mul_pos_of_neg_of_neg t0_strict_at_one (one_div_neg.mpr (mode_neg _))⟩

private theorem dot_t0_g1 : dot (fun n => (t0 n : ℂ)) (fun n => (g1 n : ℂ)) = 0 := by
  apply odd_freq
  intro n
  simp only [t0_even, g1, g0, mode_even, Int.cast_neg, neg_mul, Complex.ofReal_neg, mul_neg]

private theorem dot_t1_g0 : dot (fun n => (t1 n : ℂ)) (fun n => (g0 n : ℂ)) = 0 := by
  apply odd_freq
  intro n
  simp only [t1, t0_even, g0, mode_even, Int.cast_neg, neg_mul, Complex.ofReal_neg]

private theorem dot_t0_g0 : dot (fun n => (t0 n : ℂ)) (fun n => (g0 n : ℂ)) = (D0 : ℂ) := by
  simp [dot, D0]

private theorem dot_t1_g1 : dot (fun n => (t1 n : ℂ)) (fun n => (g1 n : ℂ)) = (D1 : ℂ) := by
  simp [dot, D1]

def α0 (y : ℤ → ℂ) : ℂ := dot y (fun n => (g0 n : ℂ)) / (D0 : ℂ)
def α1 (y : ℤ → ℂ) : ℂ := dot y (fun n => (g1 n : ℂ)) / (D1 : ℂ)

def correction (y : ℤ → ℂ) (n : ℤ) : ℂ := α0 y * (t0 n : ℂ) + α1 y * (t1 n : ℂ)

def projected (y : ℤ → ℂ) (n : ℤ) : ℂ := (y n - correction y n) / (mode n : ℂ)

private theorem correction_dot (y z : ℤ → ℂ) :
    dot (correction y) z =
      α0 y * dot (fun n => (t0 n : ℂ)) z + α1 y * dot (fun n => (t1 n : ℂ)) z := by
  unfold dot correction
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun n _ => by ring)

theorem projected_moments (y : ℤ → ℂ) :
    (∑ n ∈ freq, projected y n) = 0 ∧ (∑ n ∈ freq, (n : ℂ) * projected y n) = 0 := by
  have h0 : ∀ n, projected y n = (y n - correction y n) * (g0 n : ℂ) := by
    intro n
    simp only [projected, g0, div_eq_mul_inv, one_mul, Complex.ofReal_inv]
  have h1 : ∀ n : ℤ, (n : ℂ) * projected y n = (y n - correction y n) * (g1 n : ℂ) := by
    intro n
    rw [h0]
    simp only [g1, Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  have d0 : (D0 : ℂ) ≠ 0 := by exact_mod_cast D0_pos.ne'
  have d1 : (D1 : ℂ) ≠ 0 := by exact_mod_cast D1_pos.ne'
  constructor
  · simp_rw [h0, sub_mul, sum_sub_distrib]
    change dot y _ - dot (correction y) _ = 0
    rw [correction_dot, dot_t0_g0, dot_t1_g0]
    simp [α0, div_mul_cancel₀ _ d0]
  · simp_rw [h1, sub_mul, sum_sub_distrib]
    change dot y _ - dot (correction y) _ = 0
    rw [correction_dot, dot_t0_g1, dot_t1_g1]
    simp [α1, div_mul_cancel₀ _ d1]

private abbrev supports := fun i : Fin 719 => sinSqSupport (center i)
private abbrev weights := fun i : Fin 719 => sinSqWeight (center i)

def yRow (c : Fin 719 → ℂ) : ℤ → ℂ :=
  crossRow 5 (13 / 8) (lowFreq supports) (lowCoeff (13 / 8) supports weights c)

def lam (c : Fin 719 → ℂ) (i : Fin 719) : ℂ := alpha 360 (projected (yRow c)) (i.val + 1)

private theorem atomRow_eq (i : Fin 719) (n : ℤ) :
    atomRow (13 / 8) supports weights i n = weight i n * (mode n : ℂ) := by
  simp only [atomRow, lowCoeff]
  rw [sum_eq_single i]
  · simp only [Pi.single_eq_same, one_mul, weight]
    split_ifs with hn
    · congr 1
      unfold mode AEGIS.CvSMomentBasisV1.iw
      push_cast
      linear_combination ((2 * (Real.pi : ℂ) * (n : ℂ) / ((13 : ℂ) / 8))^2) * Complex.I_sq
    · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (mem_univ i) h

/-- The actual low-row residual of the chosen atom coefficients is the sum
of the two corrections. The same vectors appear in the archived projector. -/
theorem low_residual_eq_correction (c : Fin 719 → ℂ) {n : ℤ} (hn : n ∈ freq) :
    yRow c n - ∑ i, lam c i * atomRow (13 / 8) supports weights i n = correction (yRow c) n := by
  have hm := projected_moments (yRow c)
  have hinv := inverse_weights (projected (yRow c)) hm.1 hm.2 hn
  simp_rw [atomRow_eq, ← mul_assoc]
  rw [← Finset.sum_mul]
  change yRow c n - (∑ i, alpha 360 (projected (yRow c)) (i.val + 1) * weight i n) *
    (mode n : ℂ) = correction (yRow c) n
  rw [hinv, projected, div_mul_cancel₀]
  · ring
  · exact_mod_cast (mode_neg n).ne

private theorem normSq_comb (a b : ℂ) (u v : ℝ) :
    ‖a * (u : ℂ) + b * (v : ℂ)‖ ^ 2 =
      ‖a‖ ^ 2 * u ^ 2 + ‖b‖ ^ 2 * v ^ 2 + 2 * (a * conj b).re * (u * v) := by
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.sq_norm, Complex.sq_norm]
  have h : (a * (u : ℂ) * conj (b * (v : ℂ))).re = (a * conj b).re * (u * v) := by
    rw [map_mul, Complex.conj_ofReal]
    rw [show a * (u : ℂ) * (conj b * (v : ℂ)) = (a * conj b) * ((u*v : ℝ) : ℂ)
      by push_cast; ring, Complex.re_mul_ofReal]
  rw [h]
  ring

def A0 : ℝ := ∑ n ∈ freq, (t0 n) ^ 2

def A1 : ℝ := ∑ n ∈ freq, (t1 n) ^ 2

private theorem sum_t0_t1 : ∑ n ∈ freq, t0 n * t1 n = 0 := by
  have h : (∑ n ∈ freq, (t0 n : ℂ) * (t1 n : ℂ)) = 0 := by
    apply odd_freq
    intro n
    simp only [t0_even, t1, Int.cast_neg, neg_mul, Complex.ofReal_neg, mul_neg]
  exact_mod_cast h

theorem correction_energy (y : ℤ → ℂ) :
    ∑ n ∈ freq, ‖correction y n‖ ^ 2 = ‖α0 y‖ ^ 2 * A0 + ‖α1 y‖ ^ 2 * A1 := by
  simp only [correction]
  simp_rw [normSq_comb]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_t0_t1]
  simp [A0, A1]

/-- The archive's rank-one columns before the factor `Gam`. The input
`v` is the full integer `Vt` column, with frequencies indexed by ℤ. -/
def archiveU (v : ℤ → ℤ) (i : Fin 719) : ℤ :=
  let n := (i.val : ℤ) - 360;
  -(archivePhi n * v n) + 2 * (archivePhi (n + 1) * v (n + 1)) -
    archivePhi (n + 2) * v (n + 2)

theorem archiveU_apply (v : ℤ → ℤ) (c : Fin 719 → ℂ) :
    (∑ i, c i * (archiveU v i : ℂ)) =
      4 * ∑ n ∈ freq, (∑ i, c i * weight i n) * (archivePhi n * v n : ℤ) := by
  rw [← stencil_on_complex_vector c (fun n => (archivePhi n * v n : ℤ))]
  apply sum_congr rfl
  intro i _
  unfold archiveU
  dsimp only
  have h1 : (i.val : ℤ) - 360 + 1 = (i.val : ℤ) - 359 := by omega
  have h2 : (i.val : ℤ) - 360 + 2 = (i.val : ℤ) - 358 := by omega
  rw [h1, h2]
  push_cast
  ring

/-- The low-frequency pair of projector corrections and the actual high
rows account for the same `rowBudget` used by the window consumer. -/
theorem rowBudget_eq_corrections (c : Fin 719 → ℂ) :
    rowBudget lam c =
      (‖α0 (yRow c)‖ ^ 2 * A0 + ‖α1 (yRow c)‖ ^ 2 * A1) +
      (∑ n ∈ (Icc (-1500 : ℤ) 1500).filter (fun n => n ∉ freq), ‖yRow c n‖ ^ 2) +
      gramTail2 5 (13 / 8) (lowFreq supports)
        (lowCoeff (13 / 8) supports weights c) 19 (7 / 5) 1500 := by
  let f (n : ℤ) : ℝ := ‖yRow c n - ∑ i, lam c i * atomRow (13 / 8) supports weights i n‖ ^ 2
  have split : (Icc (-1500 : ℤ) 1500).filter (· ∈ freq) = freq := by
    ext n
    simp only [mem_filter, freq, mem_Icc]
    omega
  have outside (n : ℤ) (hn : n ∉ freq) : f n = ‖yRow c n‖ ^ 2 := by
    have hz (i : Fin 719) : atomRow (13 / 8) supports weights i n = 0 := by
      apply lowCoeff_eq_zero
      rwa [lowFreq_eq_freq]
    simp only [f, hz, mul_zero, sum_const_zero, sub_zero]
  have hLow : (∑ n ∈ freq, f n) = ‖α0 (yRow c)‖ ^ 2 * A0 + ‖α1 (yRow c)‖ ^ 2 * A1 := by
    rw [← correction_energy]
    refine sum_congr rfl fun n hn => ?_
    simp only [f, low_residual_eq_correction c hn]
  have hHigh : (∑ n ∈ (Icc (-1500 : ℤ) 1500).filter (· ∉ freq), f n) =
      ∑ n ∈ (Icc (-1500 : ℤ) 1500).filter (· ∉ freq), ‖yRow c n‖ ^ 2 :=
    sum_congr rfl fun n hn => outside n (mem_filter.mp hn).2
  change (∑ n ∈ Icc (-1500 : ℤ) 1500, f n) + _ = _
  rw [← sum_filter_add_sum_filter_not (Icc (-1500 : ℤ) 1500) (· ∈ freq) f,
    split, hLow, hHigh]

end

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.inverse_weights
#print axioms AEGIS.Hfin1500Binding.projected_moments
#print axioms AEGIS.Hfin1500Binding.low_residual_eq_correction

#print axioms AEGIS.Hfin1500Binding.correction_energy
#print axioms AEGIS.Hfin1500Binding.archiveU_apply

#print axioms AEGIS.Hfin1500Binding.rowBudget_eq_corrections
