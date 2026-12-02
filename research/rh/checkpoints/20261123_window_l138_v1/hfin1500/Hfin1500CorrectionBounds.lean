import Hfin1500Pform

open Finset
open scoped BigOperators

namespace AEGIS.Hfin1500Binding

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 600

private theorem phi_neg (n : ℤ) : archivePhi n < 0 := by
  unfold archivePhi
  have h : (0 : ℤ) ≤ n * n := mul_self_nonneg n
  nlinarith

private theorem midMode_neg (n : ℤ) : midMode n < 0 := by
  exact div_neg_of_neg_of_pos (by exact_mod_cast phi_neg n) (by positivity)

theorem ediv_gap (a b : ℤ) (hb : b ≠ 0) :
    |(a : ℝ) / b - (a / b : ℤ)| ≤ 1 := by
  have h₀ := Int.emod_nonneg a hb
  have h₁ := Int.emod_lt_abs a hb
  have he := Int.emod_add_ediv_mul a b
  have e : (a : ℝ) / (b : ℝ) - ((a / b : ℤ) : ℝ) =
      ((a % b : ℤ) : ℝ) / (b : ℝ) := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    field_simp
    exact_mod_cast (show a - b * (a / b) = a % b by linarith [mul_comm b (a / b)])
  rw [e, abs_div, abs_of_nonneg (by exact_mod_cast h₀), div_le_iff₀ (by
    exact abs_pos.mpr (by exact_mod_cast hb)), one_mul, ← Int.cast_abs]
  exact_mod_cast h₁.le

private theorem rounded_inverse (n : ℤ) :
    |1 / midMode n - t0 n| ≤ 1 / 2 ^ 100 := by
  have e : 1 / midMode n - t0 n =
      ((((13 ^ 2 * 2 ^ 172 : ℤ) : ℝ) / (archivePhi n : ℝ)) -
        (archiveG0 n : ℝ)) / 2 ^ 100 := by
    unfold midMode t0
    have h : (archivePhi n : ℝ) ≠ 0 := by exact_mod_cast (phi_neg n).ne
    field_simp
    push_cast
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100)]
  exact div_le_div_of_nonneg_right (ediv_gap _ _ (phi_neg n).ne) (by positivity)

private theorem midpoint_inverse_large {n : ℤ} (hn : n ∈ freq) :
    1 / 2 ^ 22 ≤ |1 / midMode n| := by
  have hI : -360 ≤ n ∧ n ≤ 360 := mem_Icc.mp hn
  have hL : (-360 : ℝ) ≤ n := by exact_mod_cast hI.1
  have hR : (n : ℝ) ≤ 360 := by exact_mod_cast hI.2
  have hs : (n : ℝ)^2 ≤ 360^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hL)]
  have e : midMode n =
      -(256 / 169 : ℝ) * (11651972255721781414236 / 2 ^ 70) * (n : ℝ)^2 - 1 / 4 := by
    unfold midMode archivePhi
    push_cast
    ring
  rw [one_div (midMode n), abs_inv, inv_eq_one_div, abs_of_neg (midMode_neg _)]
  apply one_div_le_one_div_of_le (neg_pos.mpr (midMode_neg _))
  rw [e]
  norm_num at *
  nlinarith

/-- Reciprocal error at the base width, with room below the archive gamma. -/
theorem reciprocal_error_zero_strong {n : ℤ} (hn : n ∈ freq) :
    |g0 n - t0 n| ≤ (1 / 10 ^ 18) * |t0 n| := by
  let θ : ℝ := 1 / 10 ^ 19
  have hm := mode_error n
  change |mode n - midMode n| ≤ θ * |midMode n| at hm
  have hm' : (1 - θ) * |midMode n| ≤ |mode n| := by
    have h := abs_sub_abs_le_abs_sub (midMode n) (mode n)
    rw [abs_sub_comm] at h
    linarith
  have hp : 0 < |mode n| := abs_pos.mpr (mode_neg _).ne
  have hq : 0 < |midMode n| := abs_pos.mpr (midMode_neg _).ne
  have hInv : |g0 n - 1 / midMode n| ≤ (2 / 10 ^ 19) * |1 / midMode n| := by
    have e : g0 n - 1 / midMode n = (midMode n - mode n) / (mode n * midMode n) := by
      unfold g0
      field_simp [(mode_neg n).ne, (midMode_neg n).ne]
    rw [e, abs_div, abs_mul, abs_sub_comm, div_le_iff₀ (mul_pos hp hq),
      abs_div, abs_one]
    rw [show (2 / 10 ^ 19 : ℝ) * (1 / |midMode n|) * (|mode n| * |midMode n|) =
        (2 / 10 ^ 19) * |mode n| by field_simp]
    calc
      _ ≤ θ * |midMode n| := hm
      _ ≤ (2 / 10 ^ 19 : ℝ) * ((1 - θ) * |midMode n|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num [θ]) hq.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)
  have hr := rounded_inverse n
  have hnorm := abs_sub_abs_le_abs_sub (1 / midMode n) (t0 n)
  have hbig := midpoint_inverse_large hn
  have ht : 1 / 2 ^ 23 ≤ |t0 n| := by linarith
  calc
    _ ≤ |g0 n - 1 / midMode n| + |1 / midMode n - t0 n| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g0 n - 1 / midMode n) (1 / midMode n - t0 n)
    _ ≤ (2 / 10 ^ 19) * |1 / midMode n| + 1 / 2 ^ 100 := add_le_add hInv hr
    _ ≤ _ := by linarith

theorem reciprocal_error_zero {n : ℤ} (hn : n ∈ freq) :
    |g0 n - t0 n| ≤ (1 / 10 ^ 15) * |t0 n| :=
  (reciprocal_error_zero_strong hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-- The second rounded correction uses the same reciprocal and the exact frequency. -/
theorem reciprocal_error_one {n : ℤ} (hn : n ∈ freq) :
    |g1 n - t1 n| ≤ (1 / 10 ^ 15) * |t1 n| := by
  rw [g1, t1, ← mul_sub, abs_mul, abs_mul]
  calc
    _ ≤ |(n : ℝ)| * ((1 / 10 ^ 15) * |t0 n|) :=
      mul_le_mul_of_nonneg_left (reciprocal_error_zero hn) (abs_nonneg _)
    _ = _ := by ring

theorem mixed_norm_lower (t g : ℤ → ℝ)
    (h : ∀ n ∈ freq, |g n - t n| ≤ (1 / 10 ^ 15) * |t n|) :
    (1 - 1 / 10 ^ 15) * (∑ n ∈ freq, t n ^ 2) ≤ ∑ n ∈ freq, t n * g n := by
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have e : |t n * (g n - t n)| ≤ (1 / 10 ^ 15) * t n ^ 2 := by
    rw [abs_mul, ← sq_abs]
    calc
      _ ≤ |t n| * ((1 / 10 ^ 15) * |t n|) :=
        mul_le_mul_of_nonneg_left (h n hn) (abs_nonneg _)
      _ = _ := by ring
  have h' := (abs_le.mp e).1
  nlinarith

/-- Certified lower denominators for both rank-one terms of the actual projector. -/
theorem correction_denominators :
    (1 - 1 / 10 ^ 15) * A0 ≤ D0 ∧ (1 - 1 / 10 ^ 15) * A1 ≤ D1 := by
  exact ⟨mixed_norm_lower t0 g0 (fun _ => reciprocal_error_zero),
    mixed_norm_lower t1 g1 (fun _ => reciprocal_error_one)⟩


private theorem list_freq_sum {R : Type*} [AddCommMonoid R] (f : ℤ → R) :
    ((List.range 721).map fun (k : ℕ) => f ((k : ℤ) - 360)).sum = ∑ n ∈ freq, f n := by
  have hr (g : ℕ → R) (k : ℕ) : ((List.range k).map g).sum = ∑ j ∈ range k, g j := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [hr]
  refine sum_nbij' (fun k : ℕ => (k : ℤ) - 360) (fun n => (n + 360).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk; rw [freq, mem_Icc]; omega
  · intro n hn; rw [freq, mem_Icc] at hn; rw [mem_range]; omega
  · intro k _; omega
  · intro n hn; rw [freq, mem_Icc] at hn; omega
  · intro k _; rfl

/-- Integer normalizations and multipliers in the archived Gram generator. -/
def archiveA0 : ℤ := 25726093858019548611673314635767854070821432580755628514198934
def archiveA1 : ℤ := 23103852989041092275890785745936356944176808014612545976480
def archiveGam0 : ℤ := 1153397705199929891
def archiveGam1 : ℤ := 1284306026084582062945

theorem archive_norms :
    A0 = (archiveA0 : ℝ) / 2 ^ 200 ∧ A1 = (archiveA1 : ℝ) / 2 ^ 200 := by
  have h0 : ((List.range 721).map fun (k : ℕ) => archiveG0 ((k : ℤ) - 360) ^ 2).sum = archiveA0 := by
    decide +kernel
  have h1 : ((List.range 721).map fun (k : ℕ) =>
      (((k : ℤ) - 360) * archiveG0 ((k : ℤ) - 360)) ^ 2).sum = archiveA1 := by
    decide +kernel
  rw [list_freq_sum (fun n => archiveG0 n ^ 2)] at h0
  rw [list_freq_sum (fun n => (n * archiveG0 n) ^ 2)] at h1
  rw [← h0, ← h1, Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
  constructor
  · exact sum_congr rfl fun n _ => by push_cast; unfold t0; ring
  · exact sum_congr rfl fun n _ => by push_cast; unfold t1 t0; ring

theorem archive_gammas :
    (1 + 1 / 1000) / ((1 - 1 / 10 ^ 15) ^ 2 * A0) ≤ (archiveGam0 : ℝ) / 2 ^ 64 ∧
    (1 + 1 / 1000) / ((1 - 1 / 10 ^ 15) ^ 2 * A1) ≤ (archiveGam1 : ℝ) / 2 ^ 64 := by
  rw [archive_norms.1, archive_norms.2]
  norm_num [archiveA0, archiveA1, archiveGam0, archiveGam1]

end

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.reciprocal_error_zero_strong
#print axioms AEGIS.Hfin1500Binding.reciprocal_error_zero
#print axioms AEGIS.Hfin1500Binding.reciprocal_error_one
#print axioms AEGIS.Hfin1500Binding.correction_denominators
#print axioms AEGIS.Hfin1500Binding.archive_norms
#print axioms AEGIS.Hfin1500Binding.archive_gammas
