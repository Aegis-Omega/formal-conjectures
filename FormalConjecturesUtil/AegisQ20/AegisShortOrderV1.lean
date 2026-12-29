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

public import FormalConjecturesUtil.AegisQ20.AegisFibreV1
public import FormalConjecturesUtil.AegisQ20.AegisSplitPrimeV1

@[expose] public section

set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

/-!
# Choosing the quotient at the actual rank cutoff

The third rank is at most 3 exp(5 y). Hence the prohibited prime range
costs at most 45 exp(10 y). This sets the order of the quotient, while
the original field and all places above each short exponent are retained.
-/

namespace AegisOmega.Discrete.Lift
open New Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField
noncomputable section

def shorter (y : ℝ) := (10/11 : ℝ) * y
def fibreBudget (y : ℝ) := splitBudget (shorter y)

theorem short_order {s m r : ℕ} {y : ℝ} (hy : 1000 ≤ y)
    (hm : exp (y/2) ≤ (m:ℝ))
    (hr : (r:ℝ) ≤ 3 * exp (5*y))
    (hp : 2 ^ s = m ^ 22) (hs : (s:ℝ) ≤ 32*y)
    (hbig : 2e6 * y ≤ exp (fibreBudget y))
    (hsmall : fibreBudget y ≤ y) :
    ∃ u : ℕ, u+1 ≤ s ∧ 2 * l₀ s * ((r+1-m)*(5*r)+1) < 2 ^ u ∧
      exp (10*y) ≤ (2:ℝ)^u ∧ (2:ℝ)^u ≤ 600000 * y * exp (10*y) := by
  have hy₀ : 0 < y := by linarith
  have hd : exp (11*y) ≤ (2:ℝ)^s := by
    rw [show (2:ℝ)^s = (m:ℝ)^22 by exact_mod_cast hp]
    calc
      _ = exp (y/2)^22 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have hs₀ : s ≠ 0 := by
    intro hh
    have h := Real.one_lt_exp_iff.mpr (by positivity : 0 < 11*y)
    rw [hh,pow_zero] at hd
    linarith
  have hl : (l₀ s : ℝ) ≤ 2592*y := by
    linarith only [hs,show (l₀ s:ℝ) ≤ 81*s from mod_cast l₀_le_mul hs₀]
  have hm₁ : 1 ≤ m := by
    have h := (one_le_exp (by positivity : 0 ≤ y/2)).trans hm
    exact_mod_cast h
  have hL : (((r+1-m)*(5*r)+1:ℕ) : ℝ) ≤ 46 * exp (10*y) := by
    have hb : (r+1-m)*(5*r)+1 ≤ r*(5*r)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have hsq : (r:ℝ)^2 ≤ (3 * exp (5*y))^2 := by gcongr
    rw [mul_pow, sq (exp _), ← exp_add, show 5*y+5*y=10*y by ring] at hsq
    calc
      _ ≤ (↑(r*(5*r)+1 : ℕ) : ℝ) := by exact_mod_cast hb
      _ ≤ _ := by
        push_cast
        linarith only [hsq,one_le_exp (by positivity : 0 ≤ 10*y)]
  have h₁ : 1 ≤ 300000 * y := by linarith
  have h₂ : 1 ≤ exp (10*y) := one_le_exp (by positivity)
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le h₁ h₂) one_lt_two
  have hhi : (2:ℝ)^(k+1) ≤ 600000*y*exp (10*y) := by rw [pow_succ]; linarith only [hk]
  refine ⟨k+1,?_,?_,(le_mul_of_one_le_left (exp_pos _).le h₁).trans hk'.le,hhi⟩
  · have hu : (2:ℝ)^(k+1) < (2:ℝ)^s := by
      apply lt_of_le_of_lt hhi
      apply lt_of_lt_of_le _ hd
      rw [show 11*y = y+10*y by ring,exp_add]
      apply mul_lt_mul_of_pos_right _ (exp_pos _)
      linarith only [hy,hbig, exp_le_exp.mpr hsmall]
    exact (pow_lt_pow_iff_right₀ one_lt_two).mp hu
  · rify
    push_cast at hL
    apply lt_of_le_of_lt _ hk'
    calc
      _ ≤ 2 * (2592*y) * (46 * exp (10*y)) := by gcongr
      _ ≤ _ := by linarith only [mul_pos hy₀ (exp_pos (10*y))]

#print axioms short_order
end
end AegisOmega.Discrete.Lift
