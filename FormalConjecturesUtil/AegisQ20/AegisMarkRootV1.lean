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

/- Q20. Uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
Modified by AEGIS on 2026-12-27. See the local attribution notices below. -/
module

public import FormalConjecturesUtil.AegisQ20.AegisMarkScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisMarkContactV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreFeeV1
public import FormalConjecturesUtil.AegisQ20.AegisMarkRankV1
public import FormalConjecturesUtil.AegisQ20.AegisWidePrimesV1
public import FormalConjecturesUtil.AegisQ20.AegisMeshV1

@[expose] public section

/-! # The signed remainder on the real line and the Q20 sample criterion. -/

/- AEGIS Q20. Uses the Annular construction and Radix packing, and
the arithmetic of Alpöge et al. in the Anthropic PBC edition
(lsernau/grh-lean, 72fead10, Apache-2.0). -/

/- AEGIS Ω, 27 December 2026. Actual paired input. Based on AegisTowerPriceV1 and AegisTowerIntegerV1.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Exact comparison with Tower, after AegisTowerProfileV1.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Use the original one-step interpolation. Derived from AegisTowerRealV1.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

/- AEGIS Ω, 27 December 2026. Staircase sampling, adapted from AegisTowerRootV1. No imported RH theorem is used.
Q20 uses the proof of Alpöge et al. as formalized by Anthropic, PBC.
-/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
/-! The paired inequality of AegisJoinedPriceV1, instantiated with the staircase fee. -/

noncomputable section
namespace AegisOmega.Tower
open Real

lemma paired {x a b L k R U V : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hk : 0 ≤ k)
    (hl : a ≤ b*L)
    (hs : x*(b*U-a*V) ≤ b)
    (hc : √x*(b*(R-U)+a*V) ≤ a*k) :
    x*R ≤ L*k*√x + 1 := by
  have hp := mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_right hl hk)) (Real.sqrt_nonneg x)
  rw [← mul_assoc,Real.mul_self_sqrt hx] at hp
  apply le_of_mul_le_mul_left _ hb
  linarith only [hp,hs]
end AegisOmega.Tower
end
end

section
/-! Upper bound on the full real half-line, without sliding the staircase across a jump. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter New

theorem one_step (P : Parameters) :
    ∀ᶠ a : ℝ in atTop, ∀ x : ℝ, a ≤ x → x ≤ a+1 →
      x * primeRemainder P.d P.q₀ x ≤ a * primeRemainder P.d P.q₀ a + 1 := by
  have hq : P.q₀.Coprime P.d :=
    Nat.Coprime.of_dvd_left (P.q₀.dvd_mul_right _) (P.coprime_q₁_d 0)
  have hd : P.d ≠ 2 := by
    intro h
    have hw := Nat.Coprime.of_dvd_left P.two_dvd_q₀ hq
    rw [h] at hw
    norm_num at hw
  filter_upwards [forward P.d P.q₀ hd hq 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (Discrete.Lift.density P.q₀ + 4)] with a ha hh x hx hx'
  have hp := Discrete.Lift.density_pos P.q₀
  have hl : 0 < log a := by linarith only [hh,hp]
  have hr := ha x hx
  rw [pow_one,← mul_div_assoc, mul_one] at hr
  have hg : (Discrete.Lift.density P.q₀ + 4) / log a ≤ 1 :=
    (div_le_iff₀ hl).mpr (by linarith only [hh])
  linarith only [hr, mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hx),hx']

end AegisOmega.Tower
end
end

section
noncomputable section
namespace AegisOmega.Band
open Real Filter Sharp New New.Data Finset AegisOmega.Tower AegisOmega.Contact

def bandConst (P : Parameters) : ℝ := 18 * (P.q₀.totient : ℝ) * exp 1000

theorem price_at {P : Parameters} (D : Data P) (hb : 0 < (#D.bPlaces : ℝ))
    (hs : D.x * (#D.bPlaces * primeRemainder P.d P.q₀ D.x₁ -
          #D.aPlaces * primeRemainder P.d 1 D.x₁) ≤ #D.bPlaces) :
    D.x * primeRemainder P.d P.q₀ D.x ≤
      bandConst P * D.logB^2 * √D.x + 1 := by
  have hL : 0 < D.logB := HasLogBound.pos D
  have hcard : (#D.aPlaces:ℝ) ≤ #D.bPlaces * D.logB :=
    D.card_aPlaces.symm ▸ D.towerDeg_le_card_bPlaces_mul
  have hk : 0 ≤ bandConst P * D.logB := by unfold bandConst; positivity
  have hg := fee_places D
  have hh := paired (R:=primeRemainder P.d P.q₀ D.x) (exp_pos _).le hb hk hcard hs
    (hg.trans_eq (by unfold bandConst;ring))
  exact hh.trans_eq (by ring)

def cost (P : Parameters) : ℝ := 4 * bandConst P + 1

lemma cost_one (P : Parameters) : 1 ≤ cost P := by
  unfold cost bandConst
  exact le_add_of_nonneg_left (by positivity)

lemma pay (P : Parameters) {y l X : ℝ} (hr : Large y)
    (hl : 0 ≤ l) (hl' : l ≤ exp (fee y)^6 + 1) (hX : 1 ≤ X) :
    bandConst P * l^2 * X + 1 ≤ cost P * exp (fee y)^12 * X := by
  have hW : 1 ≤ exp (fee y) :=
    Real.one_le_exp (by linarith only [(fee_control hr).1,U_pos hr])
  have hl₂ : l^2 ≤ 4*exp (fee y)^12 := by
    have hh : l ≤ 2*exp (fee y)^6 := by linarith only [hl',one_le_pow₀ hW (n:=6)]
    exact (pow_le_pow_left₀ hl hh 2).trans_eq (by ring)
  have hgg : 0 ≤ bandConst P := by unfold bandConst; positivity
  have hone := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW (n:=12)) hX
  have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl₂ hgg)
    (zero_le_one.trans hX)
  exact (add_le_add hr' hone).trans_eq (by unfold cost; ring)

theorem integer_price (P : Parameters) :
    ∀ᶠ n : ℕ in atTop,
      (n:ℝ) * primeRemainder P.d P.q₀ n ≤
        cost P * exp (fee (log n))^12 * √n := by
  obtain ⟨B,_,hfield⟩ := joint_fields P
  have natℝ := tendsto_natCast_atTop_atTop (R:=ℝ)
  have ht := Real.tendsto_log_atTop.comp natℝ
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  filter_upwards [hfield,ht.eventually (prime_scale P),ht.eventually (all_places P),
    (fee_top.comp ht).eventually (Discrete.Lift.wide_primes _ hf),
    ht.eventually large,ht.eventually_ge_atTop B,
    natℝ.eventually_ge_atTop 1] with n hh hq hsp hw hr hb hn
  let y := log (n:ℝ)
  change Large y at hr
  change B ≤ y at hb
  have hy : 0 ≤ y := by linarith only [hr.hy]
  have hm : B*y ≤ exp (fee y) := by
    exact (show B*y ≤ y^2 by linarith only [mul_le_mul_of_nonneg_right hb hy]).trans
      (square_le hr)
  obtain ⟨j,hj,hs⟩ := hq
  obtain ⟨D,hdx,_,hL,hpos,hjnt⟩ := hh (exp (fee y)) j hm hs hsp (hw j hj)
  have hsigned := price_at D hpos hjnt
  rw [hdx] at hsigned
  exact hsigned.trans (pay P hr (HasLogBound.pos D).le hL.2
    (Real.one_le_sqrt.mpr hn))

end AegisOmega.Band
end
end

section
noncomputable section
namespace AegisOmega.Band
open Real Filter Sharp AegisOmega.Tower

def net (y : ℝ) := 4 * U y + (log (ell y) - 9 * log y)/2
def rate (y : ℝ) := exp (net y)

variable {y z : ℝ}

lemma exact_rebate (hy : 0 < y) : rate y * y = Tower.profile y := by
  unfold rate net Tower.profile Tower.rebated
  conv_lhs => rhs; rw [← exp_log hy]
  rw [← exp_add]
  congr 1
  ring

lemma formula : exp (fee y)^12 = exp 4 * rate y := by
  unfold fee rate net
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

theorem price_ratio (hy : 0 < y) : rate y / Tower.profile y = 1/y := by
  rw [← exact_rebate hy]
  unfold rate
  field_simp

theorem vanishing : Tendsto (fun y => rate y / Tower.profile y) atTop (nhds 0) := by
  have h : Tendsto (fun y : ℝ => 1 / y) atTop (nhds 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun y : ℝ => y⁻¹) atTop (nhds 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
  exact (price_ratio hy).symm

theorem display (h : Large y) : rate y =
    exp (4 * U y) * √(ell y) / (y^4 * √y) := by
  have hp := h.pos
  apply mul_right_cancel₀ hp.ne'
  rw [exact_rebate hp,Tower.display h]
  field_simp

lemma rate_one (h : Large y) : 1 ≤ rate y := by
  have ht : 1 ≤ t y := by linarith only [(t_range h).1,h.he]
  unfold rate net
  apply Real.one_le_exp
  linarith only [U_large h,mul_le_mul_of_nonneg_left ht (tp h).le, (t_range h).1,h.he,
    h.ly,Real.log_nonneg (show 1 ≤ ell y by linarith only [h.he])]

theorem growth (hy : Large y) (hz : Large z) (h : y ≤ z) : rate y ≤ rate z := by
  have hs : 0 < slope := by linarith only [slopes.1]
  have hly : ell y ≤ ell z :=
    Real.log_le_log (mul_pos hs hy.pos) (mul_le_mul_of_nonneg_left h hs.le)
  have ht : t y ≤ t z := Real.log_le_log (D_pos y) (mono h)
  have hlog (a : ℝ) (ha : Large a) :
      2*log (U a) = log 20 + log a + log (t a) := by
    have hh := congrArg log (U_sq ha)
    rw [log_pow, log_mul (mul_pos (by norm_num) ha.pos).ne' (tp ha).ne',
      log_mul (by norm_num) ha.pos.ne'] at hh
    push_cast at hh
    exact hh
  have ha := U_pos hy
  have hb := U_pos hz
  have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne',le_sub_iff_add_le] at hl
  have hm : 3 * (log (U z) - log (U y)) ≤ U z - U y := by
    have ht' : 1 ≤ t y := by linarith only [(t_range hy).1,hy.he]
    have hg : 3 ≤ U y := by
      linarith only [U_large hy,ht',mul_le_mul_of_nonneg_left ht' (tp hy).le]
    have hr := mul_le_mul_of_nonneg_right hl ha.le
    rw [div_mul_cancel₀ _ ha.ne'] at hr
    linarith only [hr,mul_le_mul_of_nonneg_right hg
      (sub_nonneg.mpr (Real.log_le_log ha (U_mono hy hz h)))]
  apply Real.exp_le_exp.mpr
  unfold net
  linarith only [hm,hlog y hy,hlog z hz,Real.log_le_log (tp hy) ht,
    Real.log_le_log hy.ep hly,U_mono hy hz h]

end AegisOmega.Band
end
end

section
noncomputable section
namespace AegisOmega.Band
open Real Filter Sharp New AegisOmega.Tower

def constant (P : Parameters) := cost P * exp 4 + 1

theorem positive (P : Parameters) : 0 < constant P := by
  have := zero_lt_one.trans_le (cost_one P)
  unfold constant
  positivity

theorem signed (P : Parameters) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      constant P * rate (log x) * √x := by
  have hp : 0 < cost P := zero_lt_one.trans_le (cost_one P)
  have hint := integer_price P
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hint.and
    ((eventually_ge_atTop (1:ℕ)).and (((Real.tendsto_log_atTop.comp hn).eventually large).and
      (hn.eventually (one_step P)))))
  filter_upwards [eventually_ge_atTop (R:ℝ),eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually large] with x hx hx₁ hz
  let a := ⌊x⌋₊
  have hax : (a:ℝ) ≤ x := Nat.floor_le (by linarith only [hx₁])
  obtain ⟨hi,ha,hy,hf⟩ := hR a (Nat.le_floor hx)
  change Large (log (a:ℝ)) at hy
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha
  have hx' := hf x hax (Nat.lt_floor_add_one x).le
  have ht := growth hy hz (Real.log_le_log hap hax)
  have hw := one_le_mul_of_one_le_of_one_le (rate_one hz) (Real.one_le_sqrt.mpr hx₁)
  rw [Band.formula] at hi
  have hv : cost P * (exp 4 * rate (log a)) * √(a:ℝ) ≤
      cost P * (exp 4 * rate (log x)) * √x := by
    have : 0 < rate (log x) := exp_pos _
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht (exp_pos _).le) hp.le) (sqrt_le_sqrt hax)
      (Real.sqrt_nonneg _) (by positivity)
  unfold constant
  linarith only [hi,hv,hx',hw]

/-- With the same input profile the multiplicative ratio is exactly a constant
divided by log x. This is an estimate of the bound, not a ratio of remainders. -/
theorem improves (P : Parameters) {K : ℝ} (hk : 0 < K) :
    ∀ᶠ x : ℝ in atTop, constant P * rate (log x) * √x <
      K * profile (log x) * √x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (constant P / K)),
    eventually_gt_atTop (1:ℝ)] with x h hx
  have hc := (div_lt_iff₀ hk).mp h
  have hx' : 0 < x := zero_lt_one.trans hx
  rw [← exact_rebate (log_pos hx)]
  have hp : 0 < rate (log x) := exp_pos _
  apply mul_lt_mul_of_pos_right _ (Real.sqrt_pos.2 hx')
  linarith only [mul_lt_mul_of_pos_right hc hp]

end AegisOmega.Band
end
end

section
noncomputable section
namespace AegisOmega.Band
open Real Filter Sharp New AegisOmega.Tower

theorem subpower {a C : ℝ} (ha : 0 < a) (hc : 0 < C) :
    ∀ᶠ y : ℝ in atTop, C * rate y ≤ exp (a*y) := by
  filter_upwards [large,eventually_ge_atTop C,Real.tendsto_log_atTop.eventually_ge_atTop (1/a)]
    with y h hy hh
  have hd : 1 ≤ a * ell y := by rw [mul_comm]; exact (div_le_iff₀ ha).mp (hh.trans h.ly)
  have hi := pow_le_pow_left₀ zero_le_one hd 2
  rw [one_pow, mul_pow] at hi
  have h₁ := mul_le_mul_of_nonneg_left h.cube (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right hi h.ep.le
  have h₃ : 500*t y ≤ a^2 * y := by linarith only [h₁,h₂,h.ep,(t_range h).2]
  have h₄ := mul_le_mul_of_nonneg_right h₃ h.pos.le
  have hh' : 5 * U y ≤ a*y := by
    apply le_of_sq_le_sq _ (mul_nonneg ha.le h.pos.le)
    rw [mul_pow,U_sq h,mul_pow]
    linarith only [h₄]
  have ht : 1 ≤ t y := by linarith only [(t_range h).1,h.he]
  unfold rate net
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul hc.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith only [hh', Real.log_le_log hc hy, h.ly, h.logell,
    Real.log_nonneg (show 1 ≤ y by linarith only [h.hy]), h.he,
    mul_le_mul_of_nonneg_left ht (tp h).le, (t_range h).1, U_large h]

theorem power (P : Parameters) {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ x^β := by
  have hh := signed P
  filter_upwards [hh,Real.tendsto_log_atTop.eventually
    (Band.subpower (sub_pos.mpr hb) (positive P)),eventually_gt_atTop (0:ℝ)]
      with x h hf hx
  apply h.trans
  refine (mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_eq_rpow x, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← exp_add]
  congr 1
  ring

open AegisOmega.Discrete.Lift
theorem samples : SampleInput := by
  intro d inst hd β hb _
  let P : Parameters := ⟨18480, d, dvd_rfl, inst.out, by omega⟩
  obtain ⟨X,hX⟩ := eventually_atTop.mp (power P hb)
  let a := |centre d 18480| + density 18480
  have ha : 0 ≤ a := add_nonneg (abs_nonneg _) (density_pos _).le
  have hβ : 0 ≤ β := by linarith
  refine ⟨2^β + a, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop X] with r hr hx
  let t := r^4
  have ht : r ≤ t := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast hr.trans ht
  have hr' : (r:ℝ) ≤ t := by exact_mod_cast ht
  have hnode := (node_interval d 18480 t).2
  have hz : ((t:ℝ)+1) * primeRemainder d 18480 ((t:ℝ)+1) ≤ (↑t+1)^β :=
    hX _ ((hx.trans hr').trans (le_add_of_nonneg_right zero_le_one))
  have hu : ((t:ℝ)+1)^β ≤ (2:ℝ)^β * (t:ℝ)^β := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hβ
  have ha' := le_mul_of_one_le_right ha (one_le_rpow ht1 hβ)
  refine ⟨t, le_rfl, Nat.pow_le_pow_left (Nat.le_succ _) 4, ?_⟩
  unfold a at *
  linarith only [hnode, hz, hu, ha', le_abs_self (centre d 18480)]

theorem mark_riemannHypothesis : _root_.RiemannHypothesis := by
  exact rh_of_samples samples

end AegisOmega.Band
end
end

#print axioms AegisOmega.Band.mark_riemannHypothesis
