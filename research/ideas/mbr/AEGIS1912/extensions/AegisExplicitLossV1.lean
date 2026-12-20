import AegisScaleV1
import AegisRealV1

/-! An explicit price for the real arithmetic signal at a moving scale.
Here ε varies with x using the exact coefficient 99 q₀ d. We do not specialise an eventual-in-x theorem
proved only for each fixed positive ε. -/
namespace AegisOmega.Discrete.Lift
open New Real Filter
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def exponentAt (P : Parameters) (x : ℝ) := 6 * budget P (log x) / log x

def premium (P : Parameters) (x : ℝ) := exp (30 * budget P (log x))

lemma rate (P : Parameters) {x : ℝ} (hx : 1 < x) :
    x^(exponentAt P x / 6) = exp (budget P (log x)) ∧
    x^exponentAt P x = exp (budget P (log x))^6 ∧
    x^((1:ℝ)/2+5*exponentAt P x) = premium P x * √x := by
  have hp := Real.log_pos hx
  have h₀ := zero_lt_one.trans hx
  unfold exponentAt premium
  rw [Real.sqrt_eq_rpow, ← Real.exp_nat_mul]
  simp only [Real.rpow_def_of_pos h₀, ← exp_add]
  push_cast
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> field_simp; ring

/-- Simultaneous for any fixed P, with the very same premium at every exponent. -/
theorem premium_subpower (P : Parameters) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, premium P x ≤ x^δ := by
  filter_upwards [eventually_gt_atTop (1:ℝ), tendsto_log_atTop.eventually
    (budget_small P (show 0 < δ/30 by positivity))] with x hx hw
  rw [premium, rpow_def_of_pos (zero_lt_one.trans hx), exp_le_exp]
  linarith

private lemma premium_mono (P : Parameters) {x z : ℝ} (hx : 1 ≤ log x)
    (hp : 0 < x) (hz : x ≤ z) : premium P x ≤ premium P z := by
  have hl : log x ≤ log z := log_le_log hp hz
  have hf : 0 < factor P := lt_of_lt_of_le (by norm_num) (factor_min P)
  have h1 : 0 ≤ log x := by linarith
  have h₃ : 0 ≤ log z := h1.trans hl
  have h₂ := Real.log_nonneg (show 1 ≤ 5184*log x by linarith)
  unfold premium budget
  gcongr

lemma secondary_exponent (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, ∀ v : ℝ, exp (budget P y) - 1 ≤ v → y ≤ (log v)^2 := by
  filter_upwards [eventually_ge_atTop (2:ℝ), (budget_top P).eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 5184))).eventually_ge_atTop 1]
    with y hy hw hl
  change 1 ≤ log (5184*y) at hl
  intro v hv
  have hu : exp (budget P y - 1) ≤ v := by
    have h := Real.add_one_le_exp (budget P y)
    have h' := Real.add_one_le_exp (1:ℝ)
    rw [exp_sub,div_le_iff₀ (exp_pos _)]
    nlinarith
  have hs : budget P y - 1 ≤ log v :=
    (Real.le_log_iff_exp_le ((exp_pos _).trans_le hu)).mpr hu
  have hh : √y ≤ log v := by
    have h₁ : √y ≤ √(factor P * y * log (5184*y)) := by
      apply sqrt_le_sqrt
      have hb := factor_min P
      exact (le_mul_of_one_le_left (by linarith : 0 ≤ y) (by linarith : 1 ≤ factor P)).trans
        (le_mul_of_one_le_right (by nlinarith) hl)
    unfold budget at hs
    linarith
  exact (Real.sqrt_le_iff.mp hh).2

def fixedCost (P : Parameters) : ℝ := 1440*(P.q₀.totient:ℝ)+3

lemma discrete_quote (P : Parameters) {x : ℝ} (hx : 1 < x)
    (he : 0 < exponentAt P x)
    (hs : ∀ v : ℝ, exp (budget P (log x)) - 1 ≤ v →
      x * primeRemainder P.d P.q₀ (exp v) ≤ 1 ∧ -(x * primeRemainder P.d 1 (exp v)) ≤ 1)
    (h : Paid P.d P.q₀ (exponentAt P x) x) :
    x * primeRemainder P.d P.q₀ x ≤ fixedCost P * premium P x * √x := by
  obtain ⟨y,A,B,m,L,hy,ha,hb,hm,hl,hu,hr,h⟩ := h
  rw [(rate P hx).1] at hy
  have hh := hs y hy
  rw [fixedCost,mul_assoc,← (rate P hx).2.2]
  exact (normalize_places ha hb (zero_lt_one.trans hx) hl (by positivity) hr hm hh.1 hh.2 h).trans
    (scale_cost (by positivity) hl hx.le he le_rfl hu)

/-- Positive real arguments. Both endpoints share an upper coefficient taken
at x+1. This transfer does not differentiate the sampled estimate. -/
theorem quote_real (P : Parameters)
    (h : ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder P.d P.q₀ n ≤
      fixedCost P * premium P n * √(n:ℝ)) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      fixedCost P * premium P (x+1) * √x + density P.q₀ * (1/(4*x)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (h.and ((eventually_ge_atTop (1:ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1)))
  filter_upwards [eventually_ge_atTop (R:ℝ)] with x hx
  have hr := Nat.le_floor hx
  have hc : 0 < fixedCost P := by unfold fixedCost; positivity
  have ha (n : ℕ) (hn : R ≤ n) (hle : (n:ℝ) ≤ x+1) :
      (n:ℝ) * primeRemainder P.d P.q₀ n ≤ fixedCost P * premium P (x+1) * (n:ℝ)^((1:ℝ)/2) := by
    obtain ⟨hp,h₁,h₂⟩ := hR _ hn
    rw [← Real.sqrt_eq_rpow]
    exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (premium_mono P h₂ (by exact_mod_cast h₁) hle) hc.le) (sqrt_nonneg _))
  have hl := Nat.floor_le (le_trans (by positivity) hx)
  have h₁ := ha _ hr (by linarith)
  have h₂ := ha (⌊x⌋₊+1) (by omega) (by push_cast; linarith)
  have hp : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (hR _ hr).2.1
  push_cast at h₂
  have h₀ : 0 ≤ fixedCost P * premium P (x+1) := by unfold premium; positivity
  simpa only [add_sub_cancel_left,one_pow,← Real.sqrt_eq_rpow] using
    signed_between P.d P.q₀ hp (lt_add_one _) hl (Nat.lt_floor_add_one x).le
      h₀ (by norm_num) (by norm_num) h₁ h₂

#print axioms premium_subpower
#print axioms quote_real
end
end AegisOmega.Discrete.Lift
