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

/-
AEGIS arithmetic using the lower-level results of Alpöge et al. See NOTICE.
AEGIS adaptation for Lean 4.33.1 with module imports and explicit resource settings.
The leading repository header applies to this adaptation. Original notices follow.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisFibreIntegerV1
public import FormalConjecturesUtil.AegisQ20.AegisChordV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
Adapted from AEGIS2012/split/proof/AegisSplitRealV1.lean at 8db0e426.
# The signed arithmetic estimate for every sufficiently large real argument

Carry the coefficient along the actual chord from floor x to floor x + 1.
A relative change of the profile by an arbitrarily small fixed factor
and the chord error are both absorbed using the slack in the constant.
-/
namespace AegisOmega.Discrete.Lift
open Real New Filter
noncomputable section

private theorem base_mono {y z : ℝ} (hy : 1 ≤ y) (hle : y ≤ z) :
    splitBudget y ≤ splitBudget z := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have hz := hp.trans_le hle
  have he : ell y ≤ ell z := Real.log_le_log (by positivity) (by gcongr)
  have h₀ : 0 ≤ ell y := Real.log_nonneg (by linarith)
  unfold splitBudget side
  gcongr

private theorem base_next {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, splitBudget (y+1) ≤ splitBudget y + δ := by
  have ht : Tendsto ell atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 20736))
  filter_upwards [eventually_ge_atTop (1:ℝ), ht.eventually_ge_atTop 1,
    splitBudget_small hd] with y hy he hh
  have hp := zero_lt_one.trans_le hy
  have h₀ := zero_le_one.trans he
  let r := 1 + 1 / y
  have hr : 0 < r := by unfold r; positivity
  have hry : r * y = y + 1 := by unfold r; field_simp
  have he' : ell (y+1) ≤ r * ell y := by
    rw [← hry, show ell (r*y) = log r + ell y by
      unfold ell; rw [mul_left_comm, log_mul hr.ne' (by positivity)]]
    have ha := Real.log_le_sub_one_of_pos hr
    have hb := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 1/y by positivity)
    unfold r at ha ⊢
    linarith only [ha,hb]
  have hu : 22 * (y+1) + 44 ≤ r * (22*y+44) := by
    have h₁ : 1 ≤ r := by unfold r; exact le_add_of_nonneg_right (by positivity)
    linarith only [hry,h₁]
  have hs : side (y+1) ≤ r * side y := by
    rw [side, side, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    calc
      _ ≤ (r * (22*y+44)) * (r * ell y) := mul_le_mul hu he'
        (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by ring
  have hb : splitBudget (y+1) ≤ r * splitBudget y := by
    unfold splitBudget
    linarith only [he',hs]
  have h := (div_le_iff₀ hp).mpr hh
  unfold r at hb
  rw [add_mul, one_mul, one_div, inv_mul_eq_div] at hb
  exact hb.trans (add_le_add_right h _)


private theorem price_mono {y z : ℝ} (hy : 2 ≤ y) (hle : y ≤ z) :
    fibreBudget y ≤ fibreBudget z := by
  apply base_mono
  · unfold shorter; linarith only [hy]
  · unfold shorter; linarith only [hle]

private theorem price_next {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, fibreBudget (y+1) ≤ fibreBudget y + δ := by
  filter_upwards [shorter_top.eventually (base_next hd),
    eventually_ge_atTop (2:ℝ)] with y h hy
  exact (base_mono (by unfold shorter; linarith only [hy] : 1 ≤ shorter (y+1))
    (show shorter (y+1) ≤ shorter y + 1 by unfold shorter; linarith)).trans h

/-- The estimate with the visible interpolation loss. -/
theorem fibre_between (P : Parameters) {b : ℝ} (hb : 151 * (P.q₀.totient:ℝ) < b) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      b * fibrePremium (x+1) * √x + density P.q₀ * (1/(4*x)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((fibre_integer P hb).and ((eventually_ge_atTop (1:ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop (R:ℝ)] with x hx
  have hr := Nat.le_floor hx
  have hc : 0 < b := lt_of_le_of_lt (by positivity) hb
  have ha (n : ℕ) (hn : R ≤ n) (hle : (n:ℝ) ≤ x+1) :
      (n:ℝ) * primeRemainder P.d P.q₀ n ≤ b * fibrePremium (x+1) * (n:ℝ)^((1:ℝ)/2) := by
    obtain ⟨hp,h₁,h₂⟩ := hR _ hn
    rw [← Real.sqrt_eq_rpow]
    have hpos : (0:ℝ) < n := by exact_mod_cast h₁
    change 2 ≤ log (n:ℝ) at h₂
    have hcost := price_mono h₂ (Real.log_le_log hpos hle)
    apply hp.trans
    have hlow := aux_mono ((by norm_num : (0:ℝ) < 2).trans_le h₂) (Real.log_le_log hpos hle)
    unfold fibrePremium
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hcost,hlow])) hc.le) (sqrt_nonneg _)
  have hl := Nat.floor_le (le_trans (by positivity) hx)
  have h₁ := ha _ hr (by linarith)
  have h₂ := ha (⌊x⌋₊+1) (by omega) (by push_cast; linarith)
  have hp : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (hR _ hr).2.1
  push_cast at h₂
  have h₀ : 0 ≤ b * fibrePremium (x+1) := by unfold fibrePremium; positivity
  simpa only [add_sub_cancel_left,one_pow,← Real.sqrt_eq_rpow] using
    signed_between P.d P.q₀ hp (lt_add_one _) hl (Nat.lt_floor_add_one x).le
      h₀ (by norm_num) (by norm_num) h₁ h₂

private theorem fibre_premium_next {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, a * fibrePremium (x+1) ≤ b * fibrePremium x := by
  have hd : 0 < log (b/a) / 13 := div_pos (Real.log_pos ((one_lt_div ha).mpr hab)) (by norm_num)
  filter_upwards [tendsto_log_atTop.eventually (price_next hd),
    tendsto_log_atTop.eventually (aux_next hd),
    tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (1:ℝ)] with x hn hδ ht hx
  have hp := zero_lt_one.trans_le hx
  have hlog : log (x+1) ≤ log x + 1 := by
    have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [Real.log_le_iff_le_exp (by positivity), exp_add, exp_log hp]
    nlinarith only [hx,mul_le_mul_of_nonneg_left he hp.le]
  have hh := (price_mono (ht.trans (log_le_log hp (le_add_of_nonneg_right zero_le_one))) hlog).trans hn
  have hs := (aux_mono ((by norm_num : (0:ℝ) < 2).trans_le
    (ht.trans (log_le_log hp (le_add_of_nonneg_right zero_le_one)))) hlog).trans hδ
  unfold fibrePremium
  calc
    _ ≤ a * exp (log (b/a) + (12 * fibreBudget (log x) + auxExponent (log x))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh,hs])) ha.le
    _ = _ := by
      rw [exp_add, exp_log (div_pos (ha.trans hab) ha)]
      field_simp

/-- The bound is at x itself. The threshold may depend on P and c. -/
theorem fibre_real (P : Parameters) {c : ℝ} (hc : 151 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      c * fibrePremium x * √x := by
  obtain ⟨a,ha,hac⟩ := exists_between hc
  obtain ⟨b,hab,hbc⟩ := exists_between hac
  have hp : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hg := sub_pos.mpr hbc
  filter_upwards [fibre_between P ha, fibre_premium_next hp hab,
    eventually_ge_atTop (density P.q₀ / (c-b)),
    (fibreBudget_top.comp tendsto_log_atTop).eventually_ge_atTop 0, tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with x hs hm hd htop hlog hx
  have hpos := zero_lt_one.trans_le hx
  have hrem : density P.q₀ * (1/(4*x)) ≤ c-b := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hg).mp hd,mul_pos hg hpos]
  have hlarge : 1 ≤ fibrePremium x * √x :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (by
      change 0 ≤ fibreBudget (log x) at htop
      have he : 0 ≤ log (3*log x) := Real.log_nonneg (by linarith only [hlog])
      unfold auxExponent
      positivity)) (one_le_sqrt.mpr hx)
  have hrest := le_mul_of_one_le_right hg.le hlarge
  linarith only [hs, mul_le_mul_of_nonneg_right hm (sqrt_nonneg x),hrem,hrest]

#print axioms fibre_between
#print axioms fibre_real
end
end AegisOmega.Discrete.Lift
