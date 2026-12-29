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

/- AEGIS Q20, local arithmetic extension over 08fddd4a. Geometric inputs
via the formalization by Anthropic PBC of Alpöge et al., 72fead10. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisRadixIntegerV1
public import FormalConjecturesUtil.AegisQ20.AegisRadixGapV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! The same signed prime sum at both endpoints. Interpolation on one
unit interval is via Q20's signed_between, including the density cost.
The comparison is with Q20's internal exponent, before expanding it
to a 4 sqrt 20 + ε or 18 envelope. -/
namespace AegisOmega.Radix
open Real Filter New AegisOmega.Discrete.Lift
noncomputable section
variable {B : ℝ}

theorem signed (P : Parameters) (hb : edge < B) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (4 * width B (log x)) * √x := by
  obtain ⟨C,hc,hcb⟩ := exists_between hb
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((integer_price P hc).and
    ((eventually_ge_atTop (1:ℕ)).and
       ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1000)))
  filter_upwards [eventually_ge_atTop (R:ℝ),eventually_ge_atTop (1:ℝ),
      eventually_ge_atTop (density P.q₀),Real.tendsto_log_atTop.eventually (room hb),
      Real.tendsto_log_atTop.eventually (gap hc hcb 6)] with x hx hx1 hxq hr hg
  have hx₀ := zero_lt_one.trans_le hx1
  have shift : log (x+1) ≤ log x + 1 := by
    rw [Real.log_le_iff_le_exp (by positivity),exp_add,exp_log hx₀]
    linarith only [hx1,mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) hx₀.le]
  let w := 4*width B (log x) - 1
  have hw : 0 ≤ w := by
    have hh := (hg (log x) hr.large (by linarith)).2
    unfold w
    linarith only [hh,hr.log_min,show 0 ≤ width C (log x) from sqrt_nonneg _]
  have hn (n : ℕ) (hn : R ≤ n) (hnx : (n:ℝ) ≤ x+1) :
      (n:ℝ) * primeRemainder P.d P.q₀ n ≤ exp w * (n:ℝ)^((1:ℝ)/2) := by
    obtain ⟨h,h₁,h₂⟩ := hR _ hn
    have hp : (0:ℝ) < n := by exact_mod_cast h₁
    obtain ⟨ha,hw'⟩ := hg (log n) h₂ ((log_le_log hp hnx).trans shift)
    rw [← sqrt_eq_rpow]
    refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (sqrt_nonneg _))
    unfold w
    linarith only [ha,hw',hr.log_min]
  have hr₀ := Nat.le_floor hx
  have hxl := (Nat.lt_floor_add_one x).le
  have h₁ := hn _ hr₀ (by linarith only [Nat.floor_le hx₀.le])
  have h₂ := hn (⌊x⌋₊+1) (by omega) (by push_cast; linarith only [Nat.floor_le hx₀.le])
  have hfl : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (hR _ hr₀).2.1
  push_cast at h₂
  have hi := signed_between P.d P.q₀ hfl (lt_add_one _) (Nat.floor_le hx₀.le) hxl
    (exp_pos _).le (by norm_num) (by norm_num) h₁ h₂
  rw [add_sub_cancel_left,one_pow,← Real.sqrt_eq_rpow] at hi
  have hdens : density P.q₀ * (1/(4*x)) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hxq,hx1]
  have hrem := one_le_mul_of_one_le_of_one_le (one_le_exp hw) (Real.one_le_sqrt.mpr hx1)
  rw [show 4 * width B (log x) = 1 + w by unfold w; ring, exp_add, mul_assoc]
  linarith only [hi,hdens,hrem,mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp 1) (zero_le_one.trans hrem)]

theorem signed_1300 (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      exp (4 * √(20 * log x * log (1300 * log x))) * √x := by
  apply signed P (B:=1300)
  apply (div_lt_iff₀ (by positivity : 0 < log 2)).mpr
  linarith only [log_two_gt_d9]

/-- The ratio of the new bound to the older exponential alone is
eventually at most exp (-a log log x) for each fixed a ≥ 0. -/
theorem comparison (a : ℝ) (ha : 0 ≤ a) :
    ∀ᶠ y : ℝ in atTop,
      exp (4*width 1300 y) * exp (a*log y) ≤ exp (12*fibreBudget y) := by
  have hc : edge < 1300 := by
    apply (div_lt_iff₀ (by positivity : 0 < log 2)).mpr
    linarith only [log_two_gt_d9]
  filter_upwards [room hc,gap hc (by norm_num : (1300:ℝ) < 20736*(10/11)) (a/4)]
    with y h hg
  let B : ℝ := 20736*(10/11)
  have hy := h.large
  have hy₀ : 0 < y := by linarith only [hy]
  have he : ell (shorter y) = tax B y := by unfold B shorter tax ell; ring_nf
  have hl : log y ≤ tax B y :=
    log_le_log hy₀ (le_mul_of_one_le_left hy₀.le (by unfold B; norm_num))
  have ht : 0 ≤ tax B y := (Real.log_nonneg (by linarith only [hy] : 1 ≤ y)).trans hl
  have hw : width B y ≤ side (shorter y) := by
    unfold side width
    rw [he]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_right (by unfold shorter; linarith) ht
  have h' : width 1300 y + a/4*tax B y ≤ width B y := (hg y hy (by linarith)).2
  rw [← exp_add,exp_le_exp]
  unfold fibreBudget splitBudget
  rw [he]
  have hu : width 1300 y + a/4*log y ≤ side (shorter y) + tax B y :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ a/4))).trans
      ((h'.trans hw).trans (le_add_of_nonneg_right ht))
  calc
    _ = 4 * (width 1300 y + a/4 * log y) := by ring
    _ ≤ 4 * (side (shorter y) + tax B y) := mul_le_mul_of_nonneg_left hu (by norm_num)
    _ = _ := by ring

#check @signed
#check @signed_1300
#print axioms signed
#print axioms signed_1300
#print axioms comparison
end
end AegisOmega.Radix
