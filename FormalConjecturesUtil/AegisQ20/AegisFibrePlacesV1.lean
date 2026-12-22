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

/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
The dyadic side selection and sparse-place argument are adapted from
Levent Alpöge's proof, Anthropic readable edition at
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
We adapt the private dimension and tax estimates of AegisSplitPlacesV1 (8db0e426)
to a short order. Only that order is used to build the cube.
-/
public import FormalConjecturesUtil.AegisQ20.AegisShortOrderV1
public import FormalConjecturesUtil.AegisQ20.AegisSplitPrimeV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-! # Smaller sphere with full fibres over the short quotient -/
namespace AegisOmega.Discrete.Lift
open New Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

private theorem quot_dimension {y : ℝ} (hy : 100 ≤ y) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * ell y ≤ side y + ell y ∧
      22 * y + 44 ≤ (n : ℝ) * side y := by
  have hE : 0 < ell y := Real.log_pos (by linarith)
  have hY : 0 < 22 * y + 44 := by linarith
  have hR : 0 < side y := Real.sqrt_pos.2 (mul_pos hY hE)
  let n := ⌈side y / ell y⌉₊
  have hn : side y ≤ (n : ℝ) * ell y := (div_le_iff₀ hE).mp (Nat.le_ceil _)
  have hp : 0 < (n : ℝ) := pos_of_mul_pos_left (hR.trans_le hn) hE.le
  refine ⟨n, by exact_mod_cast hp, ?_, ?_⟩
  · have hd := Nat.ceil_lt_add_one (div_nonneg hR.le hE.le)
    exact (mul_le_mul_of_nonneg_right hd.le hE.le).trans_eq
      (by rw [add_mul, div_mul_cancel₀ _ hE.ne', one_mul])
  · apply le_of_mul_le_mul_right _ hE
    calc
      _ = side y * side y := (Real.mul_self_sqrt (mul_pos hY hE).le).symm
      _ ≤ n * ell y * side y := mul_le_mul_of_nonneg_right hn hR.le
      _ = _ := by ring

private theorem quot_tax {y : ℝ} {n s : ℕ} (hy : 100 ≤ y)
    (hl : l₀ s ≤ 3000 * y) (hn : (n : ℝ) * ell y ≤ side y + ell y) :
    3 * (l₀ s : ℝ) * n * 2 ^ n * (5184 * y) ^ n * exp (side y) ≤
      (exp (splitBudget y)) ^ 6 := by
  have hE : exp (ell y) = 20736*y := exp_log (by linarith)
  have hh : (20736 * y)^n ≤ exp (side y + ell y) := by
    rw [← hE, ← Real.exp_nat_mul]
    exact exp_le_exp.mpr hn
  have hc : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h₀ : (0:ℝ) ≤ y := by linarith
  calc
    _ ≤ 3 * (3000*y) * 2^n * 2^n * (5184*y)^n * exp (side y) := by gcongr
    _ = 9000 * y * (20736*y)^n * exp (side y) := by
      rw [show (20736:ℝ)*y = 2*2*(5184*y) by ring, mul_pow ((2:ℝ)*2) (5184*y), mul_pow (2:ℝ) 2]
      ring
    _ ≤ exp (ell y) * exp (side y + ell y) * exp (side y) := by
      have ht : 9000 * y ≤ exp (ell y) := by linarith
      gcongr
    _ = (exp (splitBudget y)) ^ 6 := by
      rw [← exp_add, ← exp_add, ← Real.exp_nat_mul]
      congr 1
      unfold splitBudget
      push_cast
      ring


/-- The field and all its rank constraints are unchanged. Only the
spherical selection of the exponents is made in a smaller quotient. -/
theorem fibre_places {P : Parameters} {j : ℕ} {y : ℝ}
    (hscl : P.PrimeScale j y (exp (fibreBudget y))) (hy : 1000 ≤ y) :
    P.SparseScale y (exp (fibreBudget y)) := by
  intro m r s hm _ hr hpow hs
  have hw := hscl.log_W_le
  rw [log_exp] at hw
  obtain ⟨u,hu,hL,huL,huH⟩ :=
    short_order hy hm hr hpow hs hscl.mul_y_le_W (by linarith only [hw,hy])
  let z := shorter y
  have hz : 100 ≤ z := by unfold z shorter; linarith only [hy]
  have hz' : 0 < z := by linarith
  have hy' : 0 < y := by linarith
  have hzdef : 22*z = 20*y := by unfold z shorter; ring
  have hwz : side z + ell z ≤ y := by
    change 100 * (6 * ((side z + ell z) / 3) + 1) ≤ y at hw
    linarith only [hw,hy]
  have hl : (l₀ s:ℝ) ≤ 3000 * z := by
    have hs₀ : s ≠ 0 := by omega
    linarith only [hzdef,hy,hs,show (l₀ s:ℝ) ≤ 81*s from mod_cast l₀_le_mul hs₀]
  obtain ⟨n,hn,h₁,h₂⟩ := quot_dimension hz
  have hnn : 2 ≤ n := by
    by_contra! he
    have hone : (n:ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
    have hel : 0 ≤ ell z := Real.log_nonneg (by linarith only [hz])
    have hsmall := mul_le_mul_of_nonneg_right hone (show 0 ≤ side z from Real.sqrt_nonneg _)
    linarith only [hsmall,h₂,hwz,hel,hzdef,hy]
  let V := (5184*z)^n
  have hv : 600000 * y ≤ V := by
    calc
      _ ≤ (5184*z)^2 := by
        linarith only [hzdef,hz,mul_le_mul_of_nonneg_right hz hz'.le]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hz]) hnn
  have hvp : 0 < V := lt_of_lt_of_le (by positivity) hv
  have hvle : V ≤ (2:ℝ)^u := by
    calc
      V ≤ (20736*z)^n := pow_le_pow_left₀ (by positivity) (by linarith only [hz]) _
      _ ≤ exp (10*y) := by
        apply (Real.log_le_iff_le_exp (by positivity)).mp
        rw [log_pow]
        change (n:ℝ)*ell z ≤ 10*y
        linarith only [h₁,hwz,hy]
      _ ≤ _ := huL
  obtain ⟨k,hk,hk'⟩ :
      ∃ k : ℕ, (2 ^ n) ^ k ≤ (2:ℝ) ^ u / V ∧ (2:ℝ) ^ u / V < (2 ^ n) ^ (k + 1) :=
    exists_nat_pow_near ((one_le_div hvp).2 hvle) (one_lt_pow₀ one_lt_two hn.ne')
  rw [pow_right_comm, le_div_iff₀ hvp] at hk
  rw [pow_right_comm, div_lt_iff₀ hvp, pow_succ', mul_pow] at hk'
  have hfit : (l₀ s * 2 ^ k) ^ n ≤ 2 ^ u := by
    have hroom : (l₀ s:ℝ) ^ n ≤ V :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hl,hz]) _
    rify
    grw [mul_pow _ (2 ^ k), hroom, ← hk, mul_comm]
  have hside : ((2:ℝ)^k)^2 ≤ exp (side z) := by
    have hd : ((2:ℝ)^k)^n ≤ exp (10*y) := by
      apply le_of_mul_le_mul_right _ hvp
      exact (hk.trans huH).trans ((mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans_eq (mul_comm _ _))
    apply le_of_pow_le_pow_left₀ hn.ne' (exp_pos _).le
    rw [pow_right_comm _ 2 n]
    apply (pow_le_pow_left₀ (by positivity) hd 2).trans
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,exp_le_exp]
    push_cast
    linarith only [h₂,hzdef]
  obtain ⟨T,hc,hcard,ht⟩ := P.sparse_fibre hu hfit hL
  refine ⟨T,hc,?_,ht⟩
  push_cast at hcard
  have hb : 3 * (l₀ s:ℝ) * n * 2^n * V * ((2:ℝ)^k)^2 ≤ exp (fibreBudget y)^6 :=
    (mul_le_mul_of_nonneg_left hside (by unfold V; positivity)).trans (quot_tax hz hl h₁)
  calc
    (towerDeg s : ℝ) = 3 * l₀ s * 2^s := by simp [towerDeg_eq]
    _ = 3 * l₀ s * (2^u * 2^(s-u)) := by rw [← pow_add,Nat.add_sub_of_le (by omega : u ≤ s)]
    _ ≤ 3 * l₀ s * (2^n * (2^k)^n * V * 2^(s-u)) := by grw [hk']
    _ = (2^k)^n / (n * (2^k)^2) * 2^(s-u) * (3 * l₀ s * n * 2^n * V * (2^k)^2) := by field
    _ ≤ #T * exp (fibreBudget y)^6 := by gcongr

#print axioms fibre_places
end AegisOmega.Discrete.Lift
