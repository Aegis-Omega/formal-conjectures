/-
AEGIS Ω · Uniform supply of primes in a fixed invertible residue class.
The first Mertens estimate is obtained by elementary convolution and the
AEGIS TWIST-01 bound, using Mathlib's nonvanishing at 1 only.
-/
import AegisClassProgressionV1

set_option maxHeartbeats 1100000
noncomputable section
namespace AegisOmega.ClassSupply
open Finset Filter ArithmeticFunction
open scoped Classical

variable {q : ℕ} [NeZero q] {a : ZMod q}

/-- No GRH and no prime number theorem in progressions. K depends on the
fixed level and residue, never on the size of the window. -/
theorem supply (ha : IsUnit a) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ U : ℕ, q ≤ U → K ≤ U →
      ((U^4:ℕ):ℝ) ≤ (progress a U (U^4)).card * (K * Real.log (U^4:ℕ)) := by
  obtain ⟨B,_,h⟩ := mertens_lower ha
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (B+q.totient))
  have hk : 0 < K := by exact_mod_cast (Real.exp_pos _).trans hK
  have hkl := (Real.lt_log_iff_exp_lt (by positivity : 0 < (K:ℝ))).mpr hK
  refine ⟨K,hk,fun U hq hu => ?_⟩
  let X := U^4
  let Y := X/K
  have hU := (NeZero.pos q).trans_le hq
  have hy : U ≤ Y := by
    rw [show Y = X/K from rfl, Nat.le_div_iff_mul_le hk]
    exact (Nat.mul_le_mul_left U hu).trans
      (by rw [← sq];exact Nat.pow_le_pow_right hU (by norm_num : 2 ≤ 4))
  have hx : Y ≤ X := Nat.div_le_self _ _
  have hp : 0 < (Y:ℝ) := by exact_mod_cast hU.trans_le hy
  have hlog : Real.log K + Real.log Y ≤ Real.log X := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_div_le X K)
  have hm : 1 ≤ pr a Y X := by
    have hφ : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
    apply le_of_mul_le_mul_left _ hφ
    linarith only [h Y X (hq.trans hy) hx,hlog,hkl]
  have hX : (0:ℝ) < X := hp.trans_le (by exact_mod_cast hx)
  have hL : 0 ≤ Real.log X := Real.log_nonneg
    (by exact_mod_cast (hU.trans_le (hy.trans hx)))
  have sub : progress a Y X ⊆ progress a U X := by
    intro p h₁
    obtain ⟨h₂,h₃⟩ := mem_filter.mp h₁
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.trans_lt (mem_Ioc.mp h₂).1, (mem_Ioc.mp h₂).2⟩,h₃⟩
  calc
    (X:ℝ) ≤ (X:ℝ) * pr a Y X := le_mul_of_one_le_right hX.le hm
    _ ≤ ∑ _ ∈ progress a Y X, (K:ℝ) * Real.log X := by
      rw [pr,mul_sum]
      refine sum_le_sum fun p hP => ?_
      obtain ⟨ht,hpr,_⟩ := mem_filter.mp hP
      obtain ⟨hl,hr⟩ := mem_Ioc.mp ht
      have hq' : (X:ℝ) / p ≤ K := by
        rw [div_le_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
        exact_mod_cast (show X ≤ K * p by
          rw [Nat.mul_comm]; exact ((Nat.div_lt_iff_lt_mul hk).mp hl).le)
      rw [vonMangoldt_apply_prime hpr, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul hq' (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hr))
        (Real.log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity)
    _ ≤ (progress a U X).card * ((K:ℝ) * Real.log X) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

/-- Any exceptional family with a fixed positive power saving is eventually
smaller than half of the available primes. All sufficiently large U work. -/
theorem dominates (ha : IsUnit a) {u : ℝ} (hu : 0 < u) {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ U : ℕ in atTop, 2 * (C * ((U^4:ℕ):ℝ) ^ (1-u)) <
        ((progress a U (U^4)).card:ℝ) := by
  obtain ⟨K,hk,h⟩ := supply ha
  have hk' : 0 < (K:ℝ) := by exact_mod_cast hk
  let A := (2*C+1)*K
  have hA : 0 < A := by unfold A; positivity
  have ht : Tendsto (fun U : ℕ => ((U^4:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0))
  have hl := ht.eventually ((isLittleO_log_rpow_atTop hu).bound
    (show 0 < 1 / A from by positivity))
  filter_upwards [hl,eventually_ge_atTop q,eventually_ge_atTop K,eventually_ge_atTop 2]
    with U hL hq hK h₀
  let x := ((U^4:ℕ):ℝ)
  have hx : 1 < x := by
    unfold x
    exact_mod_cast one_lt_pow₀ (show 1 < U from h₀) (by decide : (4:ℕ) ≠ 0)
  have hx₀ := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  change ‖Real.log x‖ ≤ 1 / A * ‖x^u‖ at hL
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (by positivity), one_div,
    ← div_eq_inv_mul, le_div_iff₀ hA] at hL
  have hsmall : 2 * C * (K * Real.log x) < x ^ u := by
    have hh := mul_lt_mul_of_pos_right (show 2*C < 2*C+1 by linarith)
      (mul_pos hk' hlog)
    exact hh.trans_le (le_trans (le_of_eq (by unfold A;ring)) hL)
  apply lt_of_mul_lt_mul_right _ (mul_pos hk' hlog).le
  apply lt_of_lt_of_le _ (h U hq hK)
  change 2 * (C * x^(1-u)) * (K * Real.log x) < x
  calc
    _ = x^(1-u) * (2*C*(K*Real.log x)) := by ring
    _ < x^(1-u) * x^u := mul_lt_mul_of_pos_left hsmall (by positivity)
    _ = x := by rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]

#print axioms supply
#print axioms dominates
end AegisOmega.ClassSupply
