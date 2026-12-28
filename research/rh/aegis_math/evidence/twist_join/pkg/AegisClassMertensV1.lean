/-
AEGIS Ω · Uniform supply of primes in a fixed invertible residue class.
The first Mertens estimate is obtained by elementary convolution and the
AEGIS TWIST-01 bound, using Mathlib's nonvanishing at 1 only.
-/
import AegisClassConvolutionV1

set_option maxHeartbeats 1000000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset ArithmeticFunction

def full (X : ℕ) := ∑ n ∈ Ioc 0 X, vonMangoldt n / n

lemma logprod (X : ℕ) :
    ∑ n ∈ Ioc 0 X, Real.log n = Real.log X.factorial := by
  induction X with
  | zero => simp
  | succ x ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _), ih, Nat.factorial_succ, Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity), add_comm]

lemma floors (X : ℕ) :
    ∑ n ∈ Ioc 0 X, vonMangoldt n * ((X / n : ℕ) : ℝ) =
      ∑ n ∈ Ioc 0 X, Real.log n := by
  rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  simp [log_apply]

theorem first (X : ℕ) (hx : 0 < X) :
    Real.log X - 1 ≤ full X ∧ full X ≤ Real.log X + chev := by
  have hx' : (0:ℝ) < X := by positivity
  have e : (X:ℝ) * full X = ∑ n ∈ Ioc 0 X, vonMangoldt n * ((X:ℝ) / n) := by
    unfold full
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by ring
  constructor
  · apply le_of_mul_le_mul_left _ hx'
    rw [e,mul_sub, mul_one]
    have hl := Stirling.le_log_factorial_stirling hx.ne'
    have ha := Real.log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hx)
    have hb := Real.log_nonneg (show (1:ℝ) ≤ 2 * Real.pi by linarith [Real.pi_gt_three])
    calc
      _ ≤ Real.log X.factorial := by linarith
      _ = _ := (logprod X).symm
      _ = _ := (floors X).symm
      _ ≤ _ := by
        refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
        simpa [Nat.floor_div_eq_div] using Nat.floor_le (by positivity : 0 ≤ (X:ℝ) / n)
  apply le_of_mul_le_mul_left _ hx'
  rw [e,mul_add]
  calc
    _ ≤ ∑ n ∈ Ioc 0 X, vonMangoldt n * (((X/n:ℕ):ℝ)+1) := by
      refine sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      simpa [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one ((X:ℝ)/n)).le
    _ = (∑ n ∈ Ioc 0 X, Real.log n) + ∑ n ∈ Ioc 0 X, vonMangoldt n := by
      simp_rw [mul_add,mul_one,sum_add_distrib, floors]
    _ ≤ _ := by
      refine add_le_add ?_ ((mass X).trans_eq (mul_comm _ _))
      have h : ∑ n ∈ Ioc 0 X, Real.log n ≤ ∑ _n ∈ Ioc 0 X, Real.log X := by
        refine sum_le_sum fun n hn => Real.log_le_log ?_ ?_
        · exact_mod_cast (mem_Ioc.mp hn).1
        · exact_mod_cast (mem_Ioc.mp hn).2
      simpa using h

def powers (n : ℕ) : ℝ := (if n.Prime then 0 else vonMangoldt n) / n

lemma powers_summable : Summable powers := by
  refine (vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1)).congr fun n => ?_
  simp only [powers,vonMangoldt.residueClass, Set.indicator_apply,Set.mem_ofPred_eq,
    Subsingleton.elim (n : ZMod 1) 0, if_true]

lemma powers_pos (n : ℕ) : 0 ≤ powers n := by
  unfold powers
  split_ifs
  · simp
  · exact div_nonneg vonMangoldt_nonneg (by positivity)

def powerLoss := ∑' n, powers n

lemma loss_nonneg : 0 ≤ powerLoss := tsum_nonneg powers_pos

lemma loss (s : Finset ℕ) : ∑ n ∈ s, powers n ≤ powerLoss :=
  powers_summable.sum_le_tsum s (fun n _ => powers_pos n)

#print axioms first
#print axioms loss
end AegisOmega.ClassSupply
