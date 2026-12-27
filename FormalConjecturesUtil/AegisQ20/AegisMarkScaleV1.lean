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

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Log
public import FormalConjecturesUtil.AegisQ20.AegisRadixPackV1
public import FormalConjecturesUtil.AegisQ20.AegisMarkAnnulusV1
public import FormalConjecturesUtil.AegisQ20.AegisFibreScaleV1

@[expose] public section

/-! # The exact power-of-three step in the admissible sparse scale. -/

/- AEGIS research extension. See the accompanying note for the upstream inputs.
-/

/- AEGIS Q20. Uses the Annular construction and Radix packing, and
the arithmetic of Alpöge et al. in the Anthropic PBC edition
(lsernau/grh-lean, 72fead10, Apache-2.0). -/

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

section
/-! # A two-sided dimension estimate at the arithmetic tower slope -/
noncomputable section
namespace AegisOmega.Sharp
open Real Filter

def slope : ℝ := 891 / log 2
def ell (y : ℝ) := log (slope * y)
def width (y : ℝ) := slope * y + 1782

lemma slopes : 1000 ≤ slope ∧ slope < 1286 := by
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  unfold slope
  constructor
  · rw [le_div_iff₀ h]
    linarith only [Real.log_two_lt_d9]
  · rw [div_lt_iff₀ h]
    linarith only [Real.log_two_gt_d9]

structure Large (y : ℝ) : Prop where
  hy : 1000 ≤ y
  he : 100 ≤ ell y
  cube : 10000 * ell y ^ 3 ≤ y

lemma large : ∀ᶠ y : ℝ in atTop, Large y := by
  have h : 0 < slope := lt_of_lt_of_le (by norm_num) slopes.1
  have ht : Tendsto (fun y : ℝ => slope * y) atTop atTop := tendsto_id.const_mul_atTop h
  have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop (1000 : ℝ), (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 100,
    hh.eventually (gt_mem_nhds (show (0:ℝ) < 1/(10000*slope) by positivity))] with y hy he hf
  refine ⟨hy,he,?_⟩
  have hy' : 0 < y := by linarith
  change log (slope * y) ^ 3 / (1 * (slope * y) + 0) < _ at hf
  rw [one_mul, add_zero, div_lt_div_iff₀ (by positivity) (by positivity)] at hf
  unfold ell
  apply le_of_mul_le_mul_left _ h
  linarith only [hf]

variable {y : ℝ}

lemma Large.pos (h : Large y) : 0 < y := by linarith only [h.hy]
lemma Large.ep (h : Large y) : 0 < ell y := by linarith only [h.he]
lemma Large.wp (h : Large y) : 0 < width y := by
  have := h.pos
  have hs : 0 < slope := by linarith only [slopes.1]
  unfold width
  positivity
lemma Large.small (h : Large y) : 10000 * ell y ≤ y := by
  have hp := pow_le_pow_right₀ (show 1 ≤ ell y by linarith only [h.he]) (show 1 ≤ 3 by omega)
  rw [pow_one] at hp
  linarith only [hp,h.cube]
lemma Large.ly (h : Large y) : log y ≤ ell y :=
  Real.log_le_log h.pos (le_mul_of_one_le_left h.pos.le (by linarith only [slopes.1]))
lemma Large.logell (h : Large y) : log (ell y) ≤ ell y := by
  linarith only [Real.log_le_sub_one_of_pos h.ep]
end AegisOmega.Sharp
end
end

section
/-!
# Using the jumps in the actual power-of-three tower

The external datum is a pure integer, with exactly the defining expression
of New.l₀. No average over the tower exponent s is taken.
-/
noncomputable section
namespace AegisOmega.Annular
open Real Sharp
variable {y : ℝ}
lemma tower_cost {m s : ℕ} (hm : (m:ℝ) ≤ 2 * exp (y/2))
    (hp : 2^s = m^22) : 81 * (s:ℝ) ≤ width y := by
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^s)
    ((show (2:ℝ)^s = (m:ℝ)^22 by exact_mod_cast hp).le.trans
      (pow_le_pow_left₀ (by positivity) hm 22))
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (exp_pos _).ne', log_exp] at hlog
  push_cast at hlog
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  unfold width Sharp.slope
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,mul_right_comm _ y,div_mul_cancel₀ _ hl.ne']
  linarith only [hlog]
end AegisOmega.Annular
end
end

section
/-! The actual integral power of three, before optimizing the dimension. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp

def cap (y : ℝ) : ℕ := ⌊width y / 81⌋₊
def D (y : ℝ) : ℝ := 81 * (3 : ℝ) ^ Nat.log 3 (cap y)
def t (y : ℝ) : ℝ := log (D y)
def U (y : ℝ) : ℝ := √(20 * y * t y)

variable {y z : ℝ}

lemma mono (h : y ≤ z) : D y ≤ D z := by
  have hh : cap y ≤ cap z := Nat.floor_mono (by
    unfold width
    linarith only [mul_le_mul_of_nonneg_left h (by linarith only [slopes.1] : 0 ≤ slope)])
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right hh)) (by norm_num)

lemma actual {m s : ℕ} (hm : (m:ℝ) ≤ 2 * exp (y/2))
    (hp : 2^s = m^22) :
    (↑((3:ℕ) ^ (Nat.log 3 s + 4)) : ℝ) ≤ D y := by
  have hs : s ≤ cap y := Nat.le_floor (by linarith only [Annular.tower_cost hm hp])
  push_cast
  rw [pow_add, mul_comm, show (3:ℝ)^4 = 81 by norm_num, D]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.log_mono_right hs)) (by norm_num)

lemma D_pos (y : ℝ) : 0 < D y := by unfold D; positivity

lemma cap_pos (h : Large y) : cap y ≠ 0 := by
  have : 1 ≤ cap y := Nat.le_floor (by
    unfold width
    push_cast
    linarith only [h.hy, mul_le_mul_of_nonneg_right slopes.1 h.pos.le])
  omega

lemma D_bounds (h : Large y) : width y < 3 * D y ∧ D y ≤ width y := by
  have a : (3:ℝ) ^ Nat.log 3 (cap y) ≤ cap y := by
    exact_mod_cast Nat.pow_log_le_self 3 (cap_pos h)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (cap y)
  have c : (cap y:ℝ) + 1 ≤ (3:ℝ) ^ (Nat.log 3 (cap y)).succ := by exact_mod_cast b
  rw [pow_succ] at c
  have d : width y / 81 < (cap y:ℝ) + 1 := Nat.lt_floor_add_one _
  have e : (cap y:ℝ) ≤ width y / 81 := Nat.floor_le (div_nonneg h.wp.le (by norm_num))
  unfold D
  constructor <;> linarith only [a,c,d,e]

lemma D_large (h : Large y) : 333*y ≤ D y ∧ D y ≤ 1300*y := by
  obtain ⟨a,b⟩ := D_bounds h
  unfold width at a b
  constructor <;> linarith only [a,b,h.hy, mul_le_mul_of_nonneg_right slopes.1 h.pos.le,
    mul_le_mul_of_nonneg_right slopes.2.le h.pos.le]

lemma t_bounds (h : Large y) : ell y - 2 ≤ t y ∧ t (y+1) ≤ ell y + 3/y := by
  have hp := h.pos
  have hs : 0 < slope := by linarith only [slopes.1]
  constructor
  · have ha := (D_bounds h).1
    have h₀ := Real.log_le_log (by positivity : 0 < slope*y)
      (show slope*y ≤ 3 * D y by unfold width at ha; linarith only [ha])
    rw [Real.log_mul (by norm_num) (D_pos y).ne'] at h₀
    unfold t ell
    linarith only [h₀,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  · have hc : cap (y+1) ≠ 0 := by
      have : 1 ≤ cap (y+1) := Nat.le_floor (by
        unfold width
        push_cast
        linarith only [h.hy,slopes.1,mul_le_mul_of_nonneg_right slopes.1 hp.le])
      omega
    have ha : (3:ℝ) ^ Nat.log 3 (cap (y+1)) ≤ cap (y+1) := by
      exact_mod_cast Nat.pow_log_le_self 3 hc
    have he : (cap (y+1):ℝ) ≤ width (y+1) / 81 := Nat.floor_le (by unfold width; positivity)
    have hd : D (y+1) ≤ slope*y * (1+3/y) := by
      rw [mul_add, mul_one, mul_assoc, mul_div_cancel₀ _ hp.ne']
      unfold width at he
      unfold D
      linarith only [ha,he,slopes.1]
    have h₀ := Real.log_le_log (D_pos (y+1)) hd
    rw [Real.log_mul (by positivity) (by positivity)] at h₀
    unfold t ell
    linarith only [h₀,Real.log_le_sub_one_of_pos (show 0 < 1+3/y by positivity)]

lemma t_range (h : Large y) : ell y - 2 ≤ t y ∧ t y ≤ 2 * ell y := by
  refine ⟨(t_bounds h).1,?_⟩
  have hh := Real.log_le_log (D_pos y) (mono (show y ≤ y+1 by linarith))
  have hf : 3/y ≤ 1 := (div_le_iff₀ h.pos).mpr (by linarith only [h.hy])
  change t y ≤ t (y+1) at hh
  linarith only [hh, (t_bounds h).2,hf,h.he]

lemma tp (h : Large y) : 0 < t y := by linarith only [(t_range h).1,h.he]

lemma U_sq (h : Large y) : U y ^ 2 = 20 * y * t y :=
  Real.sq_sqrt (mul_nonneg (by linarith only [h.hy]) (tp h).le)

lemma U_large (h : Large y) : 100 * t y ^ 2 ≤ U y := by
  apply Real.le_sqrt_of_sq_le
  have ha := pow_le_pow_left₀ (tp h).le (t_range h).2 3
  linarith only [mul_le_mul_of_nonneg_right h.cube (tp h).le,
    mul_le_mul_of_nonneg_right ha (tp h).le, pow_nonneg (tp h).le 4]

end AegisOmega.Tower
end
end

section
/-! Choose the dimension using the exact staircase. Account for both roundings together. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp

variable {y : ℝ} {n H u : ℕ}

lemma U_pos (h : Large y) : 0 < U y := by
  have := tp h
  have := h.pos
  unfold U
  positivity

lemma U_small (h : Large y) : U y ≤ y := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨h.pos.le,by linarith only [mul_le_mul_of_nonneg_left (t_range h).2 h.pos.le,
    mul_le_mul_of_nonneg_left h.small h.pos.le,sq_nonneg y]⟩

structure Box (y : ℝ) (n : ℕ) : Prop where
  lo : U y ≤ n*t y
  hi : (n:ℝ)*t y ≤ U y + t y

lemma dimension (h : Large y) : ∃ n : ℕ, Box y n := by
  let n := ⌈U y / t y⌉₊
  have ht := tp h
  refine ⟨n, (div_le_iff₀ ht).mp (Nat.le_ceil _),?_⟩
  have h₁ : (n:ℝ) < U y / t y + 1 := Nat.ceil_lt_add_one (div_nonneg (U_pos h).le ht.le)
  have ha := mul_le_mul_of_nonneg_right h₁.le ht.le
  rw [add_mul, div_mul_cancel₀ _ ht.ne'] at ha
  linarith only [ha]

lemma Box.big (b : Box y n) (h : Large y) : 100 * t y ≤ n := by
  apply le_of_mul_le_mul_right _ (tp h)
  linarith only [b.lo,U_large h]

lemma Box.pos (b : Box y n) (h : Large y) : 0 < n := by
  have : 0 < (n:ℝ) := by linarith only [b.big h,tp h]
  exact_mod_cast this

lemma Box.upper (b : Box y n) (h : Large y) : (n:ℝ) ≤ y := by
  have ha : 2 ≤ t y := by linarith only [(t_range h).1,h.he]
  linarith only [b.hi, U_small h, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n),
    (t_range h).2,h.small,h.he]

lemma Box.floor (b : Box y n) (h : Large y) : y ≤ (n:ℝ)^2 * ell y := by
  apply le_of_mul_le_mul_right _ (tp h)
  have ha : 20*y ≤ (n:ℝ)^2 * t y := by
    apply le_of_mul_le_mul_right _ (tp h)
    linarith only [U_sq h,pow_le_pow_left₀ (U_pos h).le b.lo 2]
  linarith only [mul_le_mul_of_nonneg_right ha (tp h).le,
    mul_le_mul_of_nonneg_right (t_range h).2
        (mul_nonneg (sq_nonneg (n:ℝ)) (tp h).le),mul_pos h.pos (tp h)]

theorem Box.choose (b : Box y n) (h : Large y) (hl : exp (10*y) ≤ (2:ℝ)^u) :
    ∃ H : ℕ, 0 < H ∧ ((H:ℝ)*D y)^n ≤ (2:ℝ)^u ∧
      (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * (D y)^n := by
  have hn := b.pos h
  have hd := D_pos y
  have ha : (n:ℝ) ≤ D y := by
    linarith only [b.upper h,(D_large h).1,h.hy]
  have hc : (n:ℝ)^n * (D y)^n ≤ (2:ℝ)^u := by
    apply le_trans _ hl
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity), log_pow, log_pow, log_exp]
    have hh : log (n:ℝ) ≤ t y := Real.log_le_log (by positivity) ha
    rw [← t]
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n),b.hi,
      U_small h,(t_range h).2,h.small,h.he]
  have hf : (2:ℝ)^u ≤ (D y)^n * (2:ℝ)^u :=
    le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith only [(D_large h).1,h.hy]))
  obtain ⟨H,hH,h₁,h₂,_⟩ := Radix.fit_block hn hd hc hf
  exact ⟨H,hH,h₁,h₂⟩

lemma Box.joint (b : Box y n) (h : Large y) (hH : 0 < H)
    (hfit : ((H:ℝ)*D y)^n ≤ (2:ℝ)^u)
    (hhi : (2:ℝ)^u ≤ 600000*y*exp (10*y)) :
    (n:ℝ)*t y + 2*log H ≤ 2*U y - 2*t y + 1 := by
  have hn := b.pos h
  have ht := tp h
  have hd := D_pos y
  have hv : 600000*y ≤ (D y)^2 := by
    have := h.pos
    linarith only [pow_le_pow_left₀ (by positivity) (D_large h).1 2,
      mul_le_mul_of_nonneg_right h.hy h.pos.le,h.hy]
  have hlog : (n:ℝ)*(log H + t y) ≤ 2*t y + 10*y := by
    have hh := Real.log_le_log (by positivity)
      ((hfit.trans hhi).trans (mul_le_mul_of_nonneg_right hv (exp_pos _).le))
    rw [log_pow,log_mul (by positivity) hd.ne',log_mul (by positivity) (exp_pos _).ne',
      log_pow,log_exp] at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have ha := pow_le_pow_left₀ (sub_nonneg.mpr b.lo)
    (show (n:ℝ)*t y - U y ≤ t y by linarith only [b.hi]) 2
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*t y by positivity)
  linarith only [ha,U_sq h,mul_le_mul_of_nonneg_right hlog ht.le,
    mul_le_mul_of_nonneg_right (b.big h) ht.le,sq_nonneg (t y)]

lemma Box.side (b : Box y n) (h : Large y) (hH : 0 < H)
    (hl : exp (10*y) ≤ (2:ℝ)^u) (hpay : (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * (D y)^n) :
    (n:ℝ)*(t y/2-1/4) ≤ log H := by
  have hd := D_pos y
  have hh := Real.log_le_log (exp_pos _) (hl.trans hpay)
  rw [log_exp,log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,log_pow,← t] at hh
  have ht := tp h
  have hbig : 100 ≤ (n:ℝ) := by linarith only [b.big h,(t_range h).1,h.he]
  have hs : ((n:ℝ)-1)^2 * t y ≤ 20*y := by
    apply le_of_mul_le_mul_right _ ht
    have hv : ((n:ℝ)-1)*t y ≤ U y := by linarith only [b.hi]
    linarith only [pow_le_pow_left₀
      (mul_nonneg (by linarith only [hbig]) ht.le) hv 2,U_sq h]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n by linarith only [hbig])
  linarith only [hh,hs,hbig,ht,mul_le_mul_of_nonneg_right (b.big h) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg n)]

end AegisOmega.Tower
end
end

section
/-! Fit the original Annular directions even at the bottom of each step. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp Annular

variable {y : ℝ} {n H u T : ℕ}

lemma direction_rate (h : Large y) (ht : 0 < T) (ht' : (T:ℝ)^2 ≤ y) :
    log (9*(T:ℝ)) ≤ t y/2-1/2 := by
  have ht₀ : (0:ℝ) < T := by exact_mod_cast ht
  have hl : (2*(9*(T:ℝ)))^2 ≤ D y := by linarith only [ht',h.hy,(D_large h).1]
  have hh := log_le_log (by positivity) hl
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hh
  push_cast at hh
  unfold t
  linarith only [hh,Real.log_two_gt_d9]

lemma Box.room (b : Box y n) (h : Large y) (hH : 0 < H)
    (hside : (n:ℝ)*(t y/2-1/4) ≤ log H) (ht : 0 < T) (ht' : (T:ℝ)^2 ≤ y) :
    4*(9*T)^n*(2*(n*T^2)+1) ≤ H := by
  have hn := b.pos h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht₀ : (0:ℝ) < T := by exact_mod_cast ht
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hp : 4*(2*((n:ℝ)*(T:ℝ)^2)+1) ≤ y^3 := by
    have hm : (n:ℝ)*(T:ℝ)^2 ≤ y*y :=
      mul_le_mul (b.upper h) ht' (sq_nonneg _) h.pos.le
    linarith only [hm,mul_le_mul_of_nonneg_left h.hy (sq_nonneg y),h.hy,sq_nonneg (y-1)]
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  push_cast at hl
  have hh : (4*(2*((n:ℝ)*(T:ℝ)^2)+1))*(9*(T:ℝ))^n ≤ H := by
    rw [← Real.log_le_log_iff (by positivity) hH',Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    linarith only [hl,h.ly,b.big h,(t_range h).1,h.he,hside,
      mul_le_mul_of_nonneg_left (direction_rate h ht ht') hn'.le]
  rw [mul_right_comm] at hh
  exact_mod_cast hh

/- Thickness and the integer rounding of the annulus are those of
AegisAnnularRoomV1 in the AEGIS-Annular-876 release. -/
def thickness (y : ℝ) : ℕ := ⌊√y⌋₊

lemma thickness_spec (h : Large y) :
    2 ≤ thickness y ∧ (thickness y:ℝ)^2 ≤ y ∧ y ≤ 4*(thickness y:ℝ)^2 := by
  have hm : 2 ≤ thickness y := by
    apply Nat.le_floor
    apply Real.le_sqrt_of_sq_le
    push_cast
    linarith only [h.hy]
  have hf : (1:ℝ) ≤ thickness y := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hm
  have hd : √y < (thickness y:ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨hm,?_,?_⟩
  · exact (pow_le_pow_left₀ (by positivity)
      (Nat.floor_le (Real.sqrt_nonneg y)) 2).trans (Real.sq_sqrt h.pos.le).le
  · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg y)
      (show √y ≤ 2*(thickness y:ℝ) by linarith only [hf,hd]) 2
    rw [Real.sq_sqrt h.pos.le] at hh
    linarith only [hh]

theorem Box.band (b : Box y n) (h : Large y) (hH : 0 < H)
    (hl : exp (10*y) ≤ (2:ℝ)^u) (hpay : (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * (D y)^n) :
    ∃ F : Finset (Fin n → ℕ),
      ((n:ℝ)*(thickness y:ℝ)^2)*(H:ℝ)^n / (12 * √(n:ℝ) * H^2) ≤ F.card ∧ FreeBand H F := by
  obtain ⟨ht,ht',_⟩ := thickness_spec h
  have hh := dense (b.pos h) hH ht (b.room h hH (b.side h hH hl hpay) (by omega) ht')
  push_cast at hh
  exact hh

end AegisOmega.Tower
end
end

section
/-! A single charge for the rounded alphabet, the quotient, and the annular loss. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp

def fee (y : ℝ) := (2 * U y + (log (ell y) - 9 * log y) / 4 + 2) / 6

variable {y : ℝ} {n H u : ℕ}

/-- The rebate has both the thickness and the dimension. -/
lemma Box.rebate (b : Box y n) (h : Large y) :
    log 36 + 9/4*log y - log (ell y)/4 ≤
      t y + log (√(n:ℝ) * (thickness y:ℝ)^2) := by
  have hy := h.pos
  have he := h.ep
  have hn := b.pos h
  obtain ⟨ht,_,hyT⟩ := thickness_spec h
  have hT : 0 < thickness y := by omega
  have hi := Real.log_le_log hy (b.floor h)
  rw [log_mul (by positivity) he.ne',log_pow] at hi
  have hl : 36*y*y ≤ D y * (thickness y:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (D_large h).1 (sq_nonneg (thickness y:ℝ)),
      mul_le_mul_of_nonneg_left hyT hy.le,sq_nonneg y]
  have hd := Real.log_le_log (by positivity) hl
  rw [log_mul (by positivity) hy.ne',log_mul (by positivity) hy.ne',
      log_mul (D_pos y).ne' (by positivity),← t] at hd
  rw [log_mul (by positivity) (by positivity),log_sqrt (Nat.cast_nonneg n)]
  push_cast at hi
  linarith only [hi,hd]

lemma Box.charge (b : Box y n) (h : Large y) (hH : 0 < H)
    (hfit : ((H:ℝ)*D y)^n ≤ (2:ℝ)^u) (hhi : (2:ℝ)^u ≤ 600000*y*exp (10*y)) :
    36 * (D y * (exp 1 * (D y)^n)) * H^2 ≤
      (√(n:ℝ) * (thickness y:ℝ)^2) * exp (fee y)^6 := by
  have hn := b.pos h
  have hd := D_pos y
  have ht : 0 < thickness y := by have := (thickness_spec h).1; omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul hd.ne' (by positivity),log_mul (exp_pos _).ne' (by positivity),
    log_pow,log_pow,log_mul (by positivity) (by positivity),log_pow,log_exp,log_exp,← t,fee]
  push_cast
  linarith only [b.rebate h,b.joint h hH hfit hhi]

theorem Box.card (b : Box y n) (h : Large y) (hH : 0 < H)
    (hfit : ((H:ℝ)*D y)^n ≤ (2:ℝ)^u)
    (hpay : (2:ℝ)^u ≤ exp 1 * (H:ℝ)^n * (D y)^n)
    (hhi : (2:ℝ)^u ≤ 600000*y*exp (10*y)) {k : ℝ}
    (hc : ((n:ℝ)*(thickness y:ℝ)^2)*(H:ℝ)^n / (12 * √(n:ℝ) * H^2) ≤ k) :
    3 * D y * (2:ℝ)^u ≤ k * exp (fee y)^6 := by
  have hn := b.pos h
  have hd := D_pos y
  have hq := b.charge h hH hfit hhi
  apply le_trans (mul_le_mul_of_nonneg_left hpay (by positivity))
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ = (36 * (D y * (exp 1 * (D y)^n)) * H^2) * (√(n:ℝ) * (H:ℝ)^n) := by ring
    _ ≤ ((√(n:ℝ) * (thickness y:ℝ)^2) * exp (fee y)^6) * (√(n:ℝ) * (H:ℝ)^n) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by
      rw [show ((√(n:ℝ) * (thickness y:ℝ)^2) * exp (fee y)^6) * (√(n:ℝ) * (H:ℝ)^n) =
        (√(n:ℝ))^2 * (thickness y:ℝ)^2 * (H:ℝ)^n * exp (fee y)^6 by ring,
        sq_sqrt (Nat.cast_nonneg n)]

end AegisOmega.Tower
end
end

section
/-! The original Q20 IsSparse, including all higher digits. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp Finset NumberField New

theorem places_at (P : Parameters) {y : ℝ} (h : Large y)
    (hbig : 2e6 * y ≤ exp (Discrete.Lift.fibreBudget y))
    (hsmall : Discrete.Lift.fibreBudget y ≤ y) : P.SparseScale y (exp (fee y)) := by
  intro m r s hm hm' hr hp hs
  obtain ⟨u,hu,hL,huL,huH⟩ := Discrete.Lift.short_order h.hy hm hr hp hs hbig hsmall
  obtain ⟨n,b⟩ := dimension h
  obtain ⟨H,hH,hfit,hpay⟩ := b.choose h huL
  obtain ⟨F,hf,hfree⟩ := b.band h hH huL hpay
  have hd : (l₀ s:ℝ) ≤ D y := actual hm' hp
  have hc : (l₀ s * H)^n ≤ 2^u := by
    rw [mul_comm] at hfit
    have hh := (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg H)) n).trans hfit
    exact_mod_cast hh
  obtain ⟨T,hclass,ht,ht'⟩ := P.fibre_of_band hfree hu hc hL
  have hcard := b.card h hH hfit hpay huH hf
  refine ⟨T,hclass,?_,ht'⟩
  calc
    (towerDeg s : ℝ) = 3 * l₀ s * 2^s := by simp [towerDeg_eq]
    _ ≤ (#F*(2:ℝ)^(s-u)) * exp (fee y)^6 := by
      rw [show (2:ℝ)^s = (2:ℝ)^u * (2:ℝ)^(s-u) by
        rw [← pow_add,Nat.add_sub_of_le (by omega : u ≤ s)],← mul_assoc,
        mul_right_comm (#F:ℝ) ((2:ℝ)^(s-u))]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hcard) (by positivity)
      gcongr
    _ ≤ #T * exp (fee y)^6 := mul_le_mul_of_nonneg_right ht (by positivity)

theorem all_places (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, P.SparseScale y (exp (fee y)) := by
  filter_upwards [large, Discrete.Lift.fibre_prime_scale P] with y h hp
  obtain ⟨_,_,p⟩ := hp
  have hh := p.log_W_le
  rw [log_exp] at hh
  exact places_at P h p.mul_y_le_W (by linarith only [hh,h.hy])

end AegisOmega.Tower
end
end

section
/-! The fee covers every obligation of the original prime scale. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp NumberField New ClassGroup

variable {y : ℝ}

lemma fee_control (h : Large y) :
    U y / 4 ≤ fee y ∧ 100 * (6 * fee y + 1) ≤ y := by
  have ht := tp h
  have hq : 30000000 * t y ≤ y := by
    have hp := pow_le_pow_left₀ (by norm_num) h.he 2
    linarith only [h.cube,mul_le_mul_of_nonneg_right hp h.ep.le,h.he,(t_range h).2]
  have hh : U y ≤ y / 1200 := by
    apply le_of_sq_le_sq _ (by linarith only [h.hy])
    linarith only [U_sq h,mul_le_mul_of_nonneg_right hq h.pos.le,sq_nonneg y]
  have hf : 10 * ell y ≤ U y := by
    have ha : 1 ≤ t y := by linarith only [(t_range h).1,h.he]
    linarith only [U_large h, mul_le_mul_of_nonneg_right ha ht.le, (t_range h).1, h.he]
  have h₁ := Real.log_nonneg (show 1 ≤ ell y by linarith only [h.he])
  have h₂ := Real.log_nonneg (show 1 ≤ y by linarith only [h.hy])
  unfold fee
  constructor <;> linarith only [hf,h.ly,h₁,h₂,h.logell,h.he,hh,h.hy]

lemma square_le (h : Large y) : y^2 ≤ exp (fee y) := by
  apply (Real.log_le_log_iff (pow_pos h.pos _) (exp_pos _)).mp
  rw [log_exp,log_pow]
  push_cast
  have ha : 1 ≤ t y := by linarith only [(t_range h).1,h.he]
  linarith only [(fee_control h).1,h.ly,U_large h, (t_range h).1,h.he,
    mul_le_mul_of_nonneg_right ha (tp h).le]

lemma t_top : Tendsto t atTop atTop := by
  have h : Tendsto ell atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop
      (by linarith only [slopes.1] : 0 < slope))
  apply tendsto_atTop.2
  intro b
  filter_upwards [large,h.eventually_ge_atTop (b+2)] with y hy hb
  linarith only [(t_range hy).1,hb]

lemma fee_top : Tendsto fee atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [large,t_top.eventually_ge_atTop b] with y hy hb
  have ha : 1 ≤ t y := by linarith only [(t_range hy).1,hy.he]
  linarith only [(fee_control hy).1,U_large hy,mul_le_mul_of_nonneg_right ha (tp hy).le,hb,ha]

theorem prime_scale (P : Parameters) :
    ∀ᶠ y : ℝ in atTop, ∃ n : ℕ, (n:ℝ) ≤ 2*fee y ∧
      P.PrimeScale n y (exp (fee y)) := by
  let a := 99 * (P.q₀:ℝ) * P.d
  filter_upwards [large,t_top.eventually_ge_atTop a,
    fee_top.eventually_ge_atTop 2, fee_top.eventually_ge_atTop (1e12 * P.constantBound),
    (Real.tendsto_exp_atTop.comp fee_top).eventually_ge_atTop
      (2 * classNumber P.K + 2),eventually_ge_atTop (2e6:ℝ)] with y hr he hw hconst hclass hf
  let n := ⌈fee y⌉₊
  have h₀ : 0 < fee y := by linarith only [hw]
  have hbound : (n:ℝ) ≤ 2*fee y := by
    have hh : (n:ℝ) < fee y + 1 := Nat.ceil_lt_add_one h₀.le
    linarith only [hh,hw]
  have hlarge : 2e6*y ≤ exp (fee y) := le_trans (by linarith only [mul_le_mul_of_nonneg_right hf hr.pos.le]) (square_le hr)
  have hs := (fee_control hr).2
  have hy := hr.hy
  refine ⟨n,hbound,?_⟩
  constructor
  · rw [log_exp]
    linarith only [hs,hy]
  · rwa [log_exp]
  · exact hlarge
  · exact hclass
  · exact Nat.ceil_pos.mpr h₀
  · linarith only [hbound,hs,hy,hlarge]
  · rw [log_exp]
    have hside : a*y ≤ (U y / 4)^2 := by
      have heq : U y ^ 2 = 20*y*t y := U_sq hr
      rw [div_pow,heq]
      have hyp : 0 ≤ y := by linarith only [hy]
      linarith only [mul_le_mul_of_nonneg_right he hyp,
        mul_nonneg hyp (tp hr).le]
    exact hside.trans ((pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _)
      (by norm_num)) (fee_control hr).1 2).trans
      ((sq _).trans_le (mul_le_mul_of_nonneg_right (Nat.le_ceil (fee y)) h₀.le)))

end AegisOmega.Tower
end
end

section
/-! No smoothing or right shift of the staircase at the logarithmic endpoints. -/

noncomputable section
namespace AegisOmega.Tower
open Real Filter Sharp

def rebated (y : ℝ) := 4 * U y + (log (ell y) - 7 * log y)/2
def profile (y : ℝ) := exp (rebated y)
variable {y z : ℝ}

lemma display (h : Large y) : profile y =
    exp (4 * U y) * √(ell y) / (y^3 * √y) := by
  have h₁ := h.pos
  have h₂ := h.ep
  unfold profile
  apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity)) (by exact Set.mem_Ioi.mpr (by positivity))
  rw [log_exp, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp,log_sqrt h₁.le,log_sqrt h₂.le]
  unfold rebated
  push_cast
  ring

lemma U_mono (hy : Large y) (hz : Large z) (h : y ≤ z) : U y ≤ U z := by
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (by linarith only [h]) (Real.log_le_log (D_pos y) (mono h))
    (tp hy).le (by linarith only [hz.hy])

end AegisOmega.Tower
end
end
