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

public import FormalConjecturesUtil.AegisQ20.AegisFibreFeeV1
public import FormalConjecturesUtil.AegisQ20.AegisTwoScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisFibrePlacesV1
public import FormalConjecturesUtil.AegisQ20.AegisWidePrimesV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreScaleV1
public import FormalConjecturesUtil.AegisQ20.AegisCoupledPriceV1
public import FormalConjecturesUtil.AegisQ20.AegisChordV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# One-sided inequality with a separate degree for the secondary argument

Derived from AEGIS AegisFibreIntegerV1 / AegisFibreRealV1 and
SplitFeeIntegerV1 (Split 87). All applications keep the arithmetic
function, conductor, secondary conductor and sign fixed.
The underlying geometry is Levent Alpöge's (Anthropic edition, Apache 2.0).
-/
namespace AegisOmega.FibreFee
open AegisOmega.Discrete.Lift New New.Data Real Filter Finset
noncomputable section

def aux (r : ℕ) (y : ℝ) := (r : ℝ) * log (3*y)
def cut (r : ℕ) (y : ℝ) := (3*y)^r + 1
def premium (r : ℕ) (x : ℝ) := exp (12 * fibreBudget (log x) + aux r (log x))

def Tail (P : Parameters) (r : ℕ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ v : ℝ, (3 * log x)^r ≤ v →
    x * primeRemainder P.d P.q₀ (exp v) ≤ 1 ∧
    -(x * primeRemainder P.d 1 (exp v)) ≤ 1

theorem formula (r : ℕ) {x : ℝ} (hx : 1 < x) :
    premium r x = (3*log x)^r * (exp (fibreBudget (log x)))^12 := by
  unfold premium aux
  rw [exp_add, exp_nat_mul, exp_log (by have := log_pos hx; positivity), ← exp_nat_mul,mul_comm]
  norm_num

theorem fits {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26) :
    ∀ᶠ y : ℝ in atTop, 2e6*y ≤ cut r y ∧ cut r y ≤ exp (fibreBudget y) := by
  filter_upwards [eventually_ge_atTop (2e6 : ℝ), fibre_cut_fits] with y hy h
  have hp : 0 < y := by linarith only [hy]
  have h₁ : 1 ≤ 3*y := by linarith only [hy]
  constructor
  · calc
      _ ≤ y * y := mul_le_mul_of_nonneg_right hy hp.le
      _ ≤ (3*y)^r := by
        rw [← sq]
        exact (pow_le_pow_left₀ hp.le (by linarith : y ≤ 3*y) 2).trans
          (pow_le_pow_right₀ h₁ hr)
      _ ≤ _ := le_add_of_nonneg_right zero_le_one
  · exact (add_le_add_left (pow_le_pow_right₀ h₁ hu) 1).trans h.2

lemma choose_fee (P : Parameters) {c : ℝ} (hc : 33 * (P.q₀.totient:ℝ) < c) :
    ∃ κ : ℝ, 15/2 < κ ∧ κ ≤ 31 ∧ (18 + 2 * κ) * (P.q₀.totient:ℝ) < c := by
  have hq : (0:ℝ) < P.q₀.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos _)
  have hb := (lt_div_iff₀ hq).mpr hc
  have hg : (15:ℝ)/2 < min 31 ((c / P.q₀.totient - 18) / 2) :=
    lt_min (by norm_num) (by linarith)
  obtain ⟨κ,hk,h⟩ := exists_between hg
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  exact ⟨κ,hk,h₁.le, (lt_div_iff₀ hq).mp (by linarith only [h₂])⟩

private theorem fibre_box {W Z L v K : ℝ} (hW : 1 ≤ W) (hZ : 0 ≤ Z)
    (hZW : Z ≤ W) (hL : 0 ≤ L) (hL' : L ≤ W^6 + 1)
    (hv : v ≤ Z + 1) (hK : 0 ≤ K) :
    L^2 * (v + K) ≤ W^12 * (Z + (4 * (K+1) + 3)) := by
  have h₁ := one_le_pow₀ hW (n := 6)
  have h₂ : W^6 ≤ W^12 := pow_le_pow_right₀ hW (by norm_num)
  have h₃ : Z ≤ W^6 := hZW.trans (le_self_pow₀ hW (by norm_num))
  have h₄ : L^2 ≤ W^12 + 3*W^6 := calc
    _ ≤ (W^6+1)^2 := pow_le_pow_left₀ hL hL' _
    _ ≤ _ := by linarith only [h₁]
  calc
    _ ≤ L^2 * (Z + 1 + K) := mul_le_mul_of_nonneg_left (by linarith only [hv]) (sq_nonneg _)
    _ ≤ (W^12 + 3*W^6) * (Z + 1 + K) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans h₁),
        mul_le_mul_of_nonneg_right h₂ (show 0 ≤ K+1 by positivity)]

theorem quote_bound (P : Parameters) {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26)
    {κ : ℝ} (hk : 15/2 < κ) {c : ℝ} (hc : (18 + 2 * κ) * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, ∀ L v : ℝ, 0 ≤ L → L ≤ exp (fibreBudget (log x)) ^ 6 + 1 →
      v ≤ cut r (log x) →
      (18 + 2 * κ) * (P.q₀.totient:ℝ) * (L^2 * (v + exp 1000)) * √x + (1 + L) ≤
        c * premium r x * √x := by
  let a := (18 + 2 * κ) * (P.q₀.totient:ℝ)
  let u := 4 * (exp 1000 + 1) + 3
  have hκ : 0 < κ := by linarith only [hk]
  have ha : 0 ≤ a := by unfold a; positivity
  have hd : 0 < c - a := sub_pos.mpr hc
  filter_upwards [eventually_gt_atTop (1:ℝ), Real.tendsto_log_atTop.eventually (fits hr hu),
    Real.tendsto_log_atTop.eventually_ge_atTop ((a*u+3)/(c-a)+1)] with x hx hf he
  intro L v hL hL' hv
  let W := exp (fibreBudget (log x))
  let Z := (3 * log x)^r
  have hZ : 0 ≤ Z := by unfold Z; have hxlog := Real.log_pos hx; positivity
  have hv' : Z + 1 ≤ W := hf.2
  have hW : 1 ≤ W := by linarith only [hv',hZ]
  have hz : Z ≤ W := by linarith only [hv']
  have hb : L^2 * (v + exp 1000) ≤ W^12 * (Z + u) :=
    fibre_box hW hZ hz hL hL' hv (exp_pos _).le
  have h₁ : 1 + L ≤ 3 * W^12 := by
    change L ≤ W^6 + 1 at hL'
    linarith only [hL', one_le_pow₀ hW (n:=12),
      show W^6 ≤ W^12 from pow_le_pow_right₀ hW (by norm_num)]
  have h₂ : 1 + L ≤ 3 * W^12 * √x :=
    h₁.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hx.le))
  have h₃ : a*(Z + u) + 3 ≤ c*Z := by
    have hfit : 2e6 * log x ≤ Z + 1 := hf.1
    have hd' : (a*u+3)/(c-a) ≤ Z := by linarith only [he,hfit,Real.log_pos hx]
    linarith only [(div_le_iff₀ hd).mp hd']
  have hid : premium r x = W^12 * Z := by
    rw [formula r hx, mul_comm]
  rw [hid]
  change a * _ * _ + _ ≤ _
  calc
    _ ≤ a * (W^12 * (Z+u)) * √x + 3 * W^12 * √x :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha) (sqrt_nonneg _)) h₂
    _ = (a*(Z + u)+3) * (W^12 * √x) := by ring
    _ ≤ (c*Z) * (W^12 * √x) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

/-- The rank choices, least multiple and both auxiliary logarithms
accompany the price of the exact signed sum on each integer. -/
theorem fee_witness (P : Parameters) {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26)
    (htail : Tail P r) {c : ℝ} (hc : 33 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℕ in atTop,
      let W := exp (fibreBudget (log x))
      let V := cut r (log x)
      ∃ D : Data P, D.natX = x ∧
        D.natX₁ = ⌊exp V⌋₊ ∧
        IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W ^ 6) < b} D.natB ∧
        IsLeast {m : ℕ | (∃ j : ℕ, m = 2 ^ j) ∧ √x ≤ m} D.m ∧
        IsLeast {r : ℕ | (∃ j : ℕ, r = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ r} D.r ∧
        D.logX₁ ∈ Set.Icc (V - 1) V ∧ D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
        (#D.aPlaces : ℝ) ≤ #D.bPlaces * W ^ 6 ∧
        D.x * primeRemainder P.d P.q₀ D.x ≤ c * premium r x * √(x:ℝ) := by
  obtain ⟨κ,hk,h₃₁,hrate⟩ := choose_fee P hc
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  filter_upwards [ht.eventually (fibre_prime_scale P), ht.eventually_ge_atTop 1000,
    (fibreBudget_top.comp ht).eventually (wide_primes _ hf),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually htail,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (quote_bound P hr hu hk hrate),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (cap_all P hk),
    ht.eventually (fits hr hu)] with x hq hy hwindow htail hquote hcap hfit
  obtain ⟨j,hj,hs⟩ := hq
  obtain ⟨D,hxD,_,hsec,hb,hm,hr,hv,hL,hcard⟩ :=
    hs.exists_two_scale_fields (fibre_places hs hy) hfit.1 hfit.2 (hwindow j hj)
  have hdx : D.x = (x:ℝ) := D.exp_logX.trans (congrArg Nat.cast hxD)
  have hsmall := htail D.logX₁ (by
    have hlow := hv.1
    unfold cut at hlow
    simpa only [Function.comp_apply,add_sub_cancel_right] using hlow)
  have ha := fee_scaled D (by linarith only [hk]) h₃₁ (hcap D hdx) (hdx.symm ▸ hsmall.1) (hdx.symm ▸ hsmall.2)
  refine ⟨D,hxD,hsec,hb,hm,hr,hv,hL,hcard,ha.trans ?_⟩
  rw [hdx]
  exact hquote D.logB D.logX₁ (HasLogBound.pos D).le hL.2 hv.2

/-- One-sided estimate at every sufficiently large integer, for fixed parameters. -/
theorem fee_integer (P : Parameters) {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26)
    (htail : Tail P r) {c : ℝ} (hc : 33 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) * primeRemainder P.d P.q₀ n ≤
      c * premium r n * √(n:ℝ) := by
  filter_upwards [fee_witness P hr hu htail hc] with n h
  obtain ⟨D,hd,_,_,_,_,_,_,_,h⟩ := h
  have hdn : D.x = (n:ℝ) := D.exp_logX.trans (congrArg Nat.cast hd)
  rw [hdn] at h
  exact h


theorem mono (r : ℕ) {y z : ℝ} (hy : 0 < y) (hz : y ≤ z) :
    aux r y ≤ aux r z := by
  unfold aux
  gcongr

theorem next_aux (r : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, aux r (y+1) ≤ aux r y + δ := by
  filter_upwards [eventually_ge_atTop ((r:ℝ)/δ),eventually_gt_atTop (0:ℝ)] with y hy hp
  rw [div_le_iff₀ hd] at hy
  have hi := Real.log_le_sub_one_of_pos (show 0 < (y+1)/y by positivity)
  rw [Real.log_div (by positivity) hp.ne',add_div,div_self hp.ne'] at hi
  have hδ : (r:ℝ) * (1/y) ≤ δ := by rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]; linarith only [hy]
  unfold aux
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) hp.ne']
  linarith only [hδ,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) r)]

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
theorem fee_between (P : Parameters) {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26)
    (htail : Tail P r) {b : ℝ} (hb : 33 * (P.q₀.totient:ℝ) < b) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      b * premium r (x+1) * √x + density P.q₀ * (1/(4*x)) := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((fee_integer P hr hu htail hb).and ((eventually_ge_atTop (1:ℕ)).and
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2)))
  filter_upwards [eventually_ge_atTop (R:ℝ)] with x hx
  have hr := Nat.le_floor hx
  have hc : 0 < b := lt_of_le_of_lt (by positivity) hb
  have ha (n : ℕ) (hn : R ≤ n) (hle : (n:ℝ) ≤ x+1) :
      (n:ℝ) * primeRemainder P.d P.q₀ n ≤ b * premium r (x+1) * (n:ℝ)^((1:ℝ)/2) := by
    obtain ⟨hp,h₁,h₂⟩ := hR _ hn
    rw [← Real.sqrt_eq_rpow]
    have hpos : (0:ℝ) < n := by exact_mod_cast h₁
    change 2 ≤ log (n:ℝ) at h₂
    have hcost := price_mono h₂ (Real.log_le_log hpos hle)
    apply hp.trans
    have hlow := mono r ((by norm_num : (0:ℝ) < 2).trans_le h₂) (Real.log_le_log hpos hle)
    unfold premium
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hcost,hlow])) hc.le) (sqrt_nonneg _)
  have hl := Nat.floor_le (le_trans (by positivity) hx)
  have h₁ := ha _ hr (by linarith)
  have h₂ := ha (⌊x⌋₊+1) (by omega) (by push_cast; linarith)
  have hp : 0 < (⌊x⌋₊:ℝ) := by exact_mod_cast (hR _ hr).2.1
  push_cast at h₂
  have h₀ : 0 ≤ b * premium r (x+1) := by unfold premium; positivity
  simpa only [add_sub_cancel_left,one_pow,← Real.sqrt_eq_rpow] using
    signed_between P.d P.q₀ hp (lt_add_one _) hl (Nat.lt_floor_add_one x).le
      h₀ (by norm_num) (by norm_num) h₁ h₂

theorem premium_next (r : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, a * premium r (x+1) ≤ b * premium r x := by
  have hd : 0 < log (b/a) / 13 := div_pos (Real.log_pos ((one_lt_div ha).mpr hab)) (by norm_num)
  filter_upwards [tendsto_log_atTop.eventually (price_next hd),
    tendsto_log_atTop.eventually (next_aux r hd),
    tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (1:ℝ)] with x hn hδ ht hx
  have hp := zero_lt_one.trans_le hx
  have hlog : log (x+1) ≤ log x + 1 := by
    have he : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    rw [Real.log_le_iff_le_exp (by positivity), exp_add, exp_log hp]
    nlinarith only [hx,mul_le_mul_of_nonneg_left he hp.le]
  have hh := (price_mono (ht.trans (log_le_log hp (le_add_of_nonneg_right zero_le_one))) hlog).trans hn
  have hs := (mono r ((by norm_num : (0:ℝ) < 2).trans_le
    (ht.trans (log_le_log hp (le_add_of_nonneg_right zero_le_one)))) hlog).trans hδ
  unfold premium
  calc
    _ ≤ a * exp (log (b/a) + (12 * fibreBudget (log x) + aux r (log x))) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hh,hs])) ha.le
    _ = _ := by
      rw [exp_add, exp_log (div_pos (ha.trans hab) ha)]
      field_simp

/-- The bound is at x itself. The threshold may depend on P and c. -/
theorem all_real (P : Parameters) {r : ℕ} (hr : 2 ≤ r) (hu : r ≤ 26)
    (htail : Tail P r) {c : ℝ} (hc : 33 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤
      c * premium r x * √x := by
  obtain ⟨a,ha,hac⟩ := exists_between hc
  obtain ⟨b,hab,hbc⟩ := exists_between hac
  have hp : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hg := sub_pos.mpr hbc
  filter_upwards [fee_between P hr hu htail ha, premium_next r hp hab,
    eventually_ge_atTop (density P.q₀ / (c-b)),
    (fibreBudget_top.comp tendsto_log_atTop).eventually_ge_atTop 0, tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with x hs hm hd htop hlog hx
  have hpos := zero_lt_one.trans_le hx
  have hrem : density P.q₀ * (1/(4*x)) ≤ c-b := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ hg).mp hd,mul_pos hg hpos]
  have hlarge : 1 ≤ premium r x * √x :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (by
      change 0 ≤ fibreBudget (log x) at htop
      have he : 0 ≤ log (3*log x) := Real.log_nonneg (by linarith only [hlog])
      unfold aux
      positivity)) (one_le_sqrt.mpr hx)
  have hrest := le_mul_of_one_le_right hg.le hlarge
  linarith only [hs, mul_le_mul_of_nonneg_right hm (sqrt_nonneg x),hrem,hrest]


/-- Direct comparison on the identical profile used in AegisFibreRealV1. -/
theorem fee_real (P : Parameters) {c : ℝ} (hc : 33 * (P.q₀.totient:ℝ) < c) :
    ∀ᶠ x : ℝ in atTop, x * primeRemainder P.d P.q₀ x ≤ c * fibrePremium x * √x := by
  have h : Tail P 26 := poly_tail P
  simpa only [premium,aux,fibrePremium,auxExponent,Nat.cast_ofNat] using
    all_real P (by norm_num : 2 ≤ 26) le_rfl h hc

#print axioms quote_bound
#print axioms fee_witness
#print axioms fee_integer
#print axioms fee_between
#print axioms all_real
#print axioms fee_real
end
end AegisOmega.FibreFee
