import Hfin1500CorrectionBounds
import Hfin1500MatrixScale

open Finset
open scoped BigOperators

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0

private theorem rank_one_bound (N Nhat : ℂ) {A D G : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hDA : (1 - 1 / 10 ^ 15) * A ≤ D)
    (hG : (1 + 1 / 1000) / ((1 - 1 / 10 ^ 15) ^ 2 * A) ≤ G) :
    ‖N / (D : ℂ)‖ ^ 2 * A ≤ G * ‖Nhat‖ ^ 2 +
      (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A)) * ‖N - Nhat‖ ^ 2 := by
  let C : ℝ := (1 - 1 / 10 ^ 15) ^ 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  have hCscale : C * A = ((1 - 1 / 10 ^ 15) * A) ^ 2 := by dsimp [C]; ring
  have hAD : A / D ^ 2 ≤ 1 / C := by
    apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
    rw [one_div_mul_eq_div, le_div_iff₀ hC, mul_comm A C, hCscale]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hA.le) hDA 2
  have htri : ‖N‖ ≤ ‖Nhat‖ + ‖N - Nhat‖ := by
    simpa only [add_sub_cancel] using norm_add_le Nhat (N - Nhat)
  have hsplit : ‖N‖ ^ 2 ≤ (1 + 1 / 1000) * ‖Nhat‖ ^ 2 + 1001 * ‖N - Nhat‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖Nhat‖ - 1000 * ‖N - Nhat‖)]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_pow]
  calc
    (‖N‖ ^ 2 / D ^ 2) * A = ‖N‖ ^ 2 * (A / D ^ 2) := by ring
    _ ≤ ‖N‖ ^ 2 * (1 / C) := mul_le_mul_of_nonneg_left hAD (sq_nonneg _)
    _ ≤ ((1 + 1 / 1000) * ‖Nhat‖ ^ 2 + 1001 * ‖N - Nhat‖ ^ 2) * (1 / C) :=
        mul_le_mul_of_nonneg_right hsplit (by positivity)
    _ = ((1 + 1 / 1000) / C) * ‖Nhat‖ ^ 2 +
        (1001 / C) * ‖N - Nhat‖ ^ 2 := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hG (sq_nonneg ‖Nhat‖)) le_rfl

/-- Bound the actual low-row energy by the two archive pairings and the two
explicit squared numerator errors. All terms use the same atom vector. -/
theorem low_correction_energy_le (c : Fin 719 → ℂ) (V0 V1 : ℤ → ℤ) :
    (∑ n ∈ freq, ‖correction (yRow c) n‖ ^ 2) ≤
      ((archiveGam0 : ℝ) / 2 ^ 64) * ‖midPair V0 c‖ ^ 2 +
      ((archiveGam1 : ℝ) / 2 ^ 64) * ‖midPair V1 c‖ ^ 2 +
      ((1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A0)) *
        ‖dot (yRow c) (fun n => (g0 n : ℂ)) - midPair V0 c‖ ^ 2 +
      (1001 / ((1 - 1 / 10 ^ 15) ^ 2 * A1)) *
        ‖dot (yRow c) (fun n => (g1 n : ℂ)) - midPair V1 c‖ ^ 2) := by
  have hA0 : 0 < A0 := by rw [archive_norms.1]; norm_num [archiveA0]
  have hA1 : 0 < A1 := by rw [archive_norms.2]; norm_num [archiveA1]
  rw [correction_energy]
  unfold α0 α1
  have h0 := rank_one_bound (dot (yRow c) (fun n => (g0 n : ℂ))) (midPair V0 c)
    hA0 D0_pos correction_denominators.1 archive_gammas.1
  have h1 := rank_one_bound (dot (yRow c) (fun n => (g1 n : ℂ))) (midPair V1 c)
    hA1 D1_pos correction_denominators.2 archive_gammas.2
  exact (add_le_add h0 h1).trans_eq (by ring)

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.low_correction_energy_le
