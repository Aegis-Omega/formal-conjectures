import AegisControlsV1

/-!
# Removing the negative term cannot be repaired by retuning the linear offset
This check does not import the terminal theorem, even indirectly.
-/
namespace AegisOmega.Discrete.Lift.Controls
open Finset Filter Real New Topology
noncomputable section
variable {d q : ℕ} [Fact d.Prime] [NeZero q]

/-- Exact error, allowing arbitrary changes at the unused n=0. -/
lemma shift_flow {a b : ℕ → ℝ} {δ : ℝ} (ha : ∀ n, 0 < n → b n = a n + δ)
    (c k : ℝ) (n : ℕ) :
    area b k n = area a c n + δ * (((n:ℝ)+1) * harmonic n - n) + (c-k)*n := by
  have hm : harmonicMass b n = harmonicMass a n + δ * harmonic n := by
    rw [← inv_sum]
    unfold harmonicMass pref
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    change b i / i = _ + _
    rw [ha i (mem_Ioc.mp hi).1, add_div, div_eq_mul_inv δ]
  have hu : pref b n = pref a n + (n:ℝ) * δ := by
    clear hm
    induction n with
    | zero => simp [prefix_zero]
    | succ n ih =>
      rw [prefix_succ, prefix_succ, ih, ha _ (Nat.succ_pos _), Nat.cast_succ]
      ring
  rw [area_formula,area_formula,hm,hu]
  ring

theorem wrong_mass (hd : d ≠ 2) (hc : q.Coprime d) {δ : ℝ} (hp : 0 < δ)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < n → b n = flow d q n + δ) (k C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C*n ≤ area b k n := by
  have hL : Tendsto (fun n : ℕ => Real.log (↑(n+1:ℕ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  filter_upwards [sublinear hd hc zero_lt_one,
    hL.eventually (eventually_ge_atTop ((C+1+δ+k-offset d q)/δ))] with n hn hz
  rw [shift_flow hb (offset d q)]
  have hh := le_trans hz (log_add_one_le_harmonic n)
  rw [div_le_iff₀ hp] at hh
  have ht : (0:ℝ) ≤ harmonic n := by
    rw [← inv_sum]
    exact Finset.sum_nonneg fun _ _ => by positivity
  change C * n ≤ volume d q n + _ + _
  linarith [(abs_le.mp hn).1,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n),
    mul_nonneg hp.le ht]

/-- The original prime kernel with the subtraction dropped, and the same
kernel with addition instead, fail every sublinear corner test. -/
theorem wrong_sign (hd : d ≠ 2) (hc : q.Coprime d) {β : ℝ} (hb : β < 1)
    (k : ℝ) :
    ¬ Corners (area (lambdaKResidueClass d q) k) β ∧
    ¬ Corners (area (fun i => lambdaKResidueClass d q i + density q) k) β := by
  constructor
  · apply linear_fails hb zero_lt_one
    refine wrong_mass hd hc (density_pos q) ?_ k 1
    intro n hn
    rw [flow, if_neg hn.ne',sub_add_cancel]
  · apply linear_fails hb zero_lt_one
    refine wrong_mass hd hc (add_pos (density_pos q) (density_pos q)) ?_ k 1
    intro n hn
    rw [flow, if_neg hn.ne']
    ring

#print axioms wrong_sign
end
end AegisOmega.Discrete.Lift.Controls
