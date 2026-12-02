import Hfin1500CorrectionBounds
import Hfin1500MatrixScale

open Finset

namespace AEGIS.Hfin1500Binding
noncomputable section
set_option maxHeartbeats 0
set_option exponentiation.threshold 600

def archivePi : ℤ := 57952155664616982739

def archiveG1 (m : ℤ) : ℤ := m * archiveG0 m

/-- The integer Vt formula in gen_rr_gram2_probe.py. The two choices of G
are the archive's rounded even and odd reciprocals. -/
def archiveV (E : ℤ → ℤ → ℤ) (G : ℤ → ℤ) (n : ℤ) : ℤ :=
  (2 * archivePi * ∑ m ∈ freq, E n m * G m) / 2 ^ 154

def pairBeforeRounding (E : ℤ → ℤ → ℤ) (G : ℤ → ℤ) (n : ℤ) : ℝ :=
  2 * ((archivePi : ℝ) / 2 ^ 64) *
    ∑ m ∈ freq, ((E n m : ℝ) / 2 ^ 128) * ((G m : ℝ) / 2 ^ 100)

/-- One archive quotient contributes at most one ulp at scale 2⁻¹³⁸. -/
theorem archiveV_rounds (E : ℤ → ℤ → ℤ) (G : ℤ → ℤ) (n : ℤ) :
    |pairBeforeRounding E G n - (archiveV E G n : ℝ) / 2 ^ 138| ≤ 1 / 2 ^ 138 := by
  let a : ℤ := 2 * archivePi * ∑ m ∈ freq, E n m * G m
  have e : pairBeforeRounding E G n = ((a : ℝ) / ((2 ^ 154 : ℤ) : ℝ)) / 2 ^ 138 := by
    unfold pairBeforeRounding a
    push_cast
    rw [mul_sum, mul_sum, sum_div, sum_div]
    exact sum_congr rfl fun m _ => by ring
  change |pairBeforeRounding E G n - ((a / 2 ^ 154 : ℤ) : ℝ) / 2 ^ 138| ≤ _
  rw [e, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 138)]
  exact div_le_div_of_nonneg_right (ediv_gap a (2 ^ 154) (by positivity)) (by positivity)

/-- The rounding part of the numerator error for the same midpoint
coefficients used by both rank-one terms. -/
theorem midPair_rounding_error (E : ℤ → ℤ → ℤ) (G : ℤ → ℤ) (c : Fin 719 → ℂ) :
    ‖(∑ n ∈ freq, midCoeff c n * (pairBeforeRounding E G n : ℂ)) -
      midPair (archiveV E G) c‖ ≤ (∑ n ∈ freq, ‖midCoeff c n‖) / 2 ^ 138 := by
  unfold midPair
  rw [← sum_sub_distrib, sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun n _ => ?_
  rw [← mul_sub, show ((archiveV E G n : ℤ) : ℂ) / 2 ^ 138 =
    (((archiveV E G n : ℝ) / 2 ^ 138 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ ‖midCoeff c n‖ * (1 / 2 ^ 138) :=
      mul_le_mul_of_nonneg_left (archiveV_rounds E G n) (norm_nonneg _)
    _ = _ := by ring

end
end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.archiveV_rounds
#print axioms AEGIS.Hfin1500Binding.midPair_rounding_error
