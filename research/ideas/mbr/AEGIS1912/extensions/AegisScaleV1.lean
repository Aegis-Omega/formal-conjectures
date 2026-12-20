import AegisPlacesV1

/-!
# Varying the exponent of the auxiliary window
For y = log x write l = log(5184 y), M = 99 q₀ d.  The choice
w = sqrt(M y l) + l and n = ceil(sqrt(M y l)/l) satisfies BOTH
n l ≤ w and M y ≤ n w.  This uses the numerical definition of
New.Parameters.IsLargeScale (Alpöge, Anthropic readable edition,
New/Reduction/Data/Existence.lean). No estimate about zeros is used.
-/
namespace AegisOmega.Discrete.Lift
open New Filter Real NumberField
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

def factor (P : Parameters) : ℝ := 99 * P.q₀ * P.d

def budget (P : Parameters) (y : ℝ) : ℝ :=
  √(factor P * y * log (5184*y)) + log (5184*y)

lemma factor_min (P : Parameters) : 4 ≤ factor P := by
  have hq : 1 ≤ (P.q₀:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ P.q₀)
  have hd : 1 ≤ (P.d:ℝ) := by exact_mod_cast P.d_prime.pos
  unfold factor
  exact le_trans (by norm_num : (4:ℝ) ≤ 99*1*1) (by gcongr)

lemma budget_top (P : Parameters) : Tendsto (budget P) atTop atTop :=
  tendsto_atTop_mono (fun y => le_add_of_nonneg_left (sqrt_nonneg _))
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5184)))

private lemma log_small {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, log (5184*y) ≤ c*y := by
  have scale := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5184)
  have h := (isLittleO_pow_log_id_atTop (n:=1)).bound
    (by positivity : 0 < c/5184)
  filter_upwards [eventually_ge_atTop (0:ℝ), scale.eventually h] with y hy h₁
  change ‖log (5184*y) ^ 1‖ ≤ _ * ‖(5184:ℝ)*y‖ at h₁
  rw [pow_one, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 5184*y)] at h₁
  linarith [le_norm_self (log (5184*y))]

/-- The constant may depend on P. Given any positive fraction, the single
budget eventually costs less than this fraction of y. -/
theorem budget_small (P : Parameters) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, budget P y ≤ c*y := by
  have hm : 0 < factor P := lt_of_lt_of_le (by norm_num) (factor_min P)
  filter_upwards [eventually_ge_atTop (1:ℝ), log_small (by positivity : 0 < c/2),
    log_small (by positivity : 0 < c^2/(4*factor P))] with y hy h₁ h₂
  have h₃ : √(factor P*y*log (5184*y)) ≤ c*y/2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ factor P*y*(c^2/(4*factor P)*y) := by gcongr
      _ = _ := by field_simp; norm_num
  unfold budget
  linarith

private lemma rounding {f y l : ℝ} (hf : 4 ≤ f) (hy : 1 ≤ y) (hl : 1 ≤ l)
    (hly : l ≤ y) :
    ∃ n : ℕ, 2 ≤ n ∧ (n:ℝ)*l ≤ √(f*y*l) + l ∧
      f*y ≤ (n:ℝ)*(√(f*y*l) + l) := by
  let s := √(f*y*l)
  let n := ⌈s/l⌉₊
  have hl' : 0 < l := by linarith
  have hn : s ≤ (n:ℝ)*l := (div_le_iff₀ hl').mp (Nat.le_ceil _)
  have hge : 2*l ≤ s := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow,sq l,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num; exact hf) hly
      hl'.le (by linarith)) hl'.le
  have h2 : (2:ℝ) ≤ n := le_of_mul_le_mul_right (hge.trans hn) hl'
  refine ⟨n,by exact_mod_cast h2,?_,?_⟩
  · have hc := (Nat.ceil_lt_add_one (show 0 ≤ s/l by unfold s; positivity)).le
    exact (mul_le_mul_of_nonneg_right hc hl'.le).trans_eq
      (by rw [add_mul,div_mul_cancel₀ _ hl'.ne',one_mul])
  · apply le_of_mul_le_mul_right _ hl'
    calc
      _ = s*s := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ (n:ℝ)*l*(s+l) := by
        have hs : 0 ≤ s := sqrt_nonneg _
        exact mul_le_mul hn (le_add_of_nonneg_right hl'.le) hs (by positivity)
      _ = _ := by unfold s; ring

private lemma place_count {n : ℕ} {y : ℝ} (hn : 2 ≤ n) (hy : 1 ≤ y) :
    7776*y*(n:ℝ)*2^n ≤ (5184*y)^n := by
  have hc : (n:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h : 7776 * y ≤ (1296*y)^2 := by nlinarith
  calc
    _ ≤ (1296*y)^n * (2:ℝ)^n * 2^n := by
      have hh := h.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1296*y) hn)
      gcongr
    _ = _ := by rw [← mul_pow, ← mul_pow]; ring_nf

/-- All numerical fields in the actual admissible-data interface, for
a scale chosen as a function of x, not with a fixed power exponent. -/
theorem variable_scale (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, (n:ℝ) ≤ 2*budget P y ∧
      P.IsLargeScale n y (exp (budget P y)) := by
  have t := budget_top P
  have tl := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5184))
  filter_upwards [eventually_ge_atTop (1000:ℝ), tl.eventually_ge_atTop 1,
    log_small (by norm_num : (0:ℝ) < 1), t.eventually_ge_atTop (1e12 * P.constantBound),
    budget_small P (by norm_num : (0:ℝ) < 1/1200),
    (Real.tendsto_exp_atTop.comp t).eventually_ge_atTop (2 * classNumber P.K + 2)]
    with y hy hl hly hconst hsmall hclass
  change 1 ≤ log (5184*y) at hl
  rw [one_mul] at hly
  obtain ⟨n,hn,h₁,h₂⟩ := rounding (factor_min P) (by linarith : 1 ≤ y) hl hly
  change (n:ℝ)*log (5184*y) ≤ budget P y at h₁
  change factor P * y ≤ (n:ℝ)*budget P y at h₂
  have hnw := (le_mul_of_one_le_right (Nat.cast_nonneg n) hl).trans h₁
  have hpow : (5184*y)^n ≤ exp (budget P y) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact h₁
  have hmul : 2e6*y ≤ exp (budget P y) := by
    refine (le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ 5184*y) hn)).trans hpow
    nlinarith
  refine ⟨n,by linarith,?_⟩
  constructor
  · rw [log_exp]; linarith
  · rwa [log_exp]
  · exact hmul
  · exact hclass
  · omega
  · exact (add_le_add_left hnw _).trans (add_one_le_exp _)
  · rw [log_exp]
    exact h₂
  · exact hpow
  · exact (place_count hn (by linarith : 1 ≤ y)).trans hpow

/-- Lower bound within the same scale interface. It uses only two fields of
IsLargeScale, independently of the choice of integer exponent. Our budget is
within one additional log(5184 y) of every admissible log window. -/
theorem budget_near_minimum {P : Parameters} {n : ℕ} {y W : ℝ}
    (h : P.IsLargeScale n y W) :
    budget P y ≤ log W + log (5184*y) := by
  have hy := h.hundred_le
  have hp : 0 < 5184*y := by linarith
  have ht : (n:ℝ) * log (5184*y) ≤ log W := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hp n) h.pow_le
  have hw := Real.log_nonneg h.one_le
  unfold budget
  apply add_le_add_left
  apply Real.sqrt_le_iff.mpr
  refine ⟨hw,?_⟩
  calc
    _ ≤ (n:ℝ)*log W*log (5184*y) := mul_le_mul_of_nonneg_right h.le_mul_log_W
      (Real.log_nonneg (by linarith))
    _ = (n:ℝ)*log (5184*y)*log W := by ring
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right ht hw

#print axioms budget_near_minimum
#print axioms budget_small
#print axioms variable_scale
end
end AegisOmega.Discrete.Lift
