/-
Copyright 2026 Anthropic, PBC.
Licensed under the Apache License, Version 2.0.
The dyadic side selection and sparse-place argument are adapted from
Levent Alpöge's proof, Anthropic readable edition at
lsernau/grh-lean@72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/New/Reduction/Data/Existence.lean.
We choose the dimension only from the actual tower, retain the factor H²,
and account for the rounding loss inside a single exponential bound.
-/
import AegisSplitScaleV1

/-!
# An independent dimension for the places

The field modulus controls the window for primes. For the Behrend set
we use only 2^s = m^22 and the upper bound on m. The tower loss is at
most exp (2 side + 2 ell) = exp (splitBudget y)^6.
-/

namespace AegisOmega.Discrete.Lift
open New Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

private theorem cube_dimension {y : ℝ} (hy : 100 ≤ y) :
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

private theorem cube_tax {y : ℝ} {n s : ℕ} (hy : 100 ≤ y)
    (hl : l₀ s ≤ 2592 * y) (hn : (n : ℝ) * ell y ≤ side y + ell y) :
    3 * (l₀ s : ℝ) * n * 2 ^ n * (5184 * y) ^ n * exp (side y) ≤
      (exp (splitBudget y)) ^ 6 := by
  have hE : exp (ell y) = 20736*y := exp_log (by linarith)
  have hh : (20736 * y)^n ≤ exp (side y + ell y) := by
    rw [← hE, ← Real.exp_nat_mul]
    exact exp_le_exp.mpr hn
  have hc : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
  have h₀ : (0:ℝ) ≤ y := by linarith
  calc
    _ ≤ 3 * (2592*y) * 2^n * 2^n * (5184*y)^n * exp (side y) := by gcongr
    _ = 7776 * y * (20736*y)^n * exp (side y) := by
      rw [show (20736:ℝ)*y = 2*2*(5184*y) by ring, mul_pow ((2:ℝ)*2) (5184*y), mul_pow (2:ℝ) 2]
      ring
    _ ≤ exp (ell y) * exp (side y + ell y) * exp (side y) := by
      have ht : 7776 * y ≤ exp (ell y) := by linarith
      gcongr
    _ = (exp (splitBudget y)) ^ 6 := by
      rw [← exp_add, ← exp_add, ← Real.exp_nat_mul]
      congr 1
      unfold splitBudget
      push_cast
      ring

private theorem split_tower {y : ℝ} {m n s : ℕ}
    (hm : (m : ℝ) ≤ 2 * exp (y / 2)) (hs : 2 ^ s = m ^ 22)
    (hn : 22 * y + 44 ≤ (n : ℝ) * side y) :
    ((2:ℝ)^s)^2 ≤ (exp (side y)) ^ n := by
  have hh : (2:ℝ)^s = (m:ℝ)^22 := by exact_mod_cast hs
  have htwo : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have hm' : (m:ℝ) ≤ exp (1+y/2) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_right htwo (exp_pos _).le)
  rw [hh, ← pow_mul]
  calc
    _ ≤ exp (1+y/2) ^ (22*2 : ℕ) := by gcongr
    _ ≤ exp (side y) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, exp_le_exp]
      push_cast
      linarith

/-- The prime scale is used only for its growth conditions. No power
of the prime modulus occurs in the dimension of this cube. -/
theorem split_places {P : Parameters} {j : ℕ} {y : ℝ}
    (hscl : P.PrimeScale j y (exp (splitBudget y))) (hy : 100 ≤ y) :
    P.SparseScale y (exp (splitBudget y)) := by
  intro m r s hm hm' hr hpow hs
  have hp : 0 < y := by linarith
  have hw := hscl.log_W_le
  rw [log_exp] at hw
  have hlow : 1e6 * y ≤ exp y := by
    have h₁ := hscl.mul_y_le_W
    have h₂ : exp (splitBudget y) ≤ exp y := exp_le_exp.mpr (by linarith)
    linarith
  have htower : exp (11*y) ≤ (2:ℝ)^s := by
    have hh : (2:ℝ)^s = (m:ℝ)^22 := by exact_mod_cast hpow
    rw [hh]
    calc
      _ = exp (y/2)^22 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hs0 : s ≠ 0 := by
    intro h
    have hbig : (1:ℝ) < exp (11*y) := Real.one_lt_exp_iff.mpr (by positivity)
    rw [h, pow_zero] at htower
    exact not_lt.mpr htower hbig
  have hl : l₀ s ≤ 2592 * y := by
    linarith [show (l₀ s : ℝ) ≤ 81 * s from mod_cast l₀_le_mul hs0]
  have hL := mul_rank_lt_two_pow hp hlow hm hr hpow hl
  obtain ⟨n, hn, h₁, h₂⟩ := cube_dimension hy
  let V := (5184 * y)^n
  have hv : 1 ≤ V := one_le_pow₀ (by linarith : 1 ≤ 5184*y)
  have hvp := zero_lt_one.trans_le hv
  have hvle : V ≤ (2:ℝ)^s := by
    calc
      V ≤ (20736*y)^n := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ exp (11*y) := by
        apply (Real.log_le_iff_le_exp (by positivity)).mp
        rw [log_pow]
        change (n:ℝ)*ell y ≤ 11*y
        unfold splitBudget at hw
        linarith
      _ ≤ _ := htower
  obtain ⟨k, hk, hk'⟩ :
      ∃ k : ℕ, (2 ^ n) ^ k ≤ (2:ℝ) ^ s / V ∧ (2:ℝ) ^ s / V < (2 ^ n) ^ (k + 1) :=
    exists_nat_pow_near ((one_le_div hvp).2 hvle) (one_lt_pow₀ one_lt_two hn.ne')
  rw [pow_right_comm, le_div_iff₀ hvp] at hk
  rw [pow_right_comm, div_lt_iff₀ hvp, pow_succ', mul_pow] at hk'
  have hfit : (2 * l₀ s * 2 ^ k) ^ n ≤ 2 ^ s := by
    have hroom : (2 * (l₀ s:ℝ)) ^ n ≤ V :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rify
    grw [mul_pow _ (2 ^ k), hroom, ← hk, mul_comm]
  have hside : ((2:ℝ)^k)^2 ≤ exp (side y) := by
    apply le_of_pow_le_pow_left₀ hn.ne' (exp_pos _).le
    rw [pow_right_comm _ 2 n]
    have ht := (le_mul_of_one_le_right (by positivity) hv).trans hk
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans (split_tower hm' hpow h₂)
  obtain ⟨T, hc, hcard, ht⟩ := P.exists_large_isSparse hfit hL
  refine ⟨T, hc, ?_, ht⟩
  push_cast at hcard
  have hb : 3 * (l₀ s:ℝ) * n * 2^n * V * ((2:ℝ)^k)^2 ≤ exp (splitBudget y)^6 :=
    (mul_le_mul_of_nonneg_left hside (by unfold V; positivity)).trans (cube_tax hy hl h₁)
  calc
    (towerDeg s : ℝ) = 3 * l₀ s * 2^s := by simp [towerDeg_eq]
    _ ≤ 3 * l₀ s * (2^n * (2^k)^n * V) := by grw [hk']
    _ = (2^k)^n / (n * (2^k)^2) * (3 * l₀ s * n * 2^n * V * (2^k)^2) := by field
    _ ≤ #T * exp (splitBudget y)^6 := by gcongr

#print axioms split_places
end AegisOmega.Discrete.Lift
