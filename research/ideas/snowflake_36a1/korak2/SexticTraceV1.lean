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
import HasseSnowflakeCurve

/-! Twisted affine point counts and an executable Euler-criterion evaluator. -/

namespace Snowflake36a1
open Finset

/-- The Frobenius trace of the twist at a good prime. -/
def sexticTrace (p : ℕ) [NeZero p] (d : ℤ) : ℤ :=
  (p : ℤ) - Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (d : ZMod p)}

/-- Repeated squaring with a bit bound. -/
def boundedPow {R : Type*} [Monoid R] (x : R) : ℕ → ℕ → R
  | 0, _ => 1
  | fuel + 1, n =>
    let half := boundedPow x fuel (n / 2)
    if n % 2 = 0 then half * half else half * half * x

theorem boundedPow_eq {R : Type*} [Monoid R] (x : R) {fuel n : ℕ} (h : n < 2 ^ fuel) :
    boundedPow x fuel n = x ^ n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [boundedPow, hn]
  | succ k ih =>
    have hn : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    rw [boundedPow, ih hn, ← pow_add]
    split
    · congr 1
      omega
    · rw [← pow_succ]
      congr 1
      omega

/-- Executable trace for a prime at most 1023, with the exponent evaluated in ten bits. -/
def sexticTraceEuler (p : ℕ) [NeZero p] (d : ℤ) : ℤ :=
  -∑ x : ZMod p, let a := x ^ 3 + (d : ZMod p)
    if a = 0 then 0 else if boundedPow a 10 (p / 2) = 1 then 1 else -1

/-- The repeated-squaring computation counts exactly the affine points. -/
theorem sexticTrace_eq_euler (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hb : p < 1024)
    (d : ℤ) : sexticTrace p d = sexticTraceEuler p d := by
  have hcard : (Fintype.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (d : ZMod p)} : ℤ) =
      ∑ x : ZMod p, ((#{y : ZMod p | y ^ 2 = x ^ 3 + (d : ZMod p)} : ℕ) : ℤ) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    push_cast
    rfl
  have hf (x : ZMod p) :
      ((#{y : ZMod p | y ^ 2 = x ^ 3 + (d : ZMod p)} : ℕ) : ℤ) =
        quadraticChar (ZMod p) (x ^ 3 + (d : ZMod p)) + 1 := by
    rw [← quadraticChar_card_sqrts (HasseSnowflake.ringChar_ne_two p hp), Set.toFinset_ofPred]
  unfold sexticTrace sexticTraceEuler
  rw [← neg_sub, hcard]
  simp only [hf, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, add_sub_cancel_right]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  let a : ZMod p := x ^ 3 + (d : ZMod p)
  change quadraticChar (ZMod p) a =
    (if a = 0 then 0 else if boundedPow a 10 (p / 2) = 1 then 1 else -1)
  rw [boundedPow_eq a (by omega : p / 2 < 2 ^ 10)]
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    by_cases he : a ^ (p / 2) = 1
    · rw [if_pos he]
      exact (quadraticChar_one_iff_isSquare ha).2 ((ZMod.euler_criterion p ha).2 he)
    · rw [if_neg he]
      rcases quadraticChar_dichotomy ha with h | h
      · exact (he ((ZMod.euler_criterion p ha).1
          ((quadraticChar_one_iff_isSquare ha).1 h))).elim
      · exact h

/-- Reduction modulo p after each integer multiplication. -/
def modPower (p x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | fuel + 1, n =>
    let v := modPower p x fuel (n / 2)
    (if n % 2 = 0 then v * v else v * v * x) % p

private theorem modPower_cast (p x fuel n : ℕ) :
    (modPower p x fuel n : ZMod p) = boundedPow (x : ZMod p) fuel n := by
  induction fuel generalizing n with
  | zero => simp [modPower, boundedPow, ZMod.natCast_mod]
  | succ k ih =>
    rw [modPower, boundedPow, ZMod.natCast_mod]
    split <;> simp [ih]

private theorem modPower_lt {p : ℕ} (hp : 0 < p) (x fuel n : ℕ) :
    modPower p x fuel n < p := by
  cases fuel <;> exact Nat.mod_lt _ hp

/-- The same computation using natural remainders for kernel evaluation. -/
def sexticTraceNat (p : ℕ) (d : ℤ) : ℤ :=
  -∑ i ∈ Finset.range p,
    let a := (i ^ 3 + (d % (p : ℤ)).toNat) % p
    if a = 0 then 0 else if modPower p a 10 (p / 2) = 1 then 1 else -1

/-- The natural-remainder computation is exact for the affine trace. -/
theorem sexticTraceEuler_eq_nat (p : ℕ) [Fact p.Prime] :
    ∀ d : ℤ, sexticTraceEuler p d = sexticTraceNat p d := by
  intro d
  have hp := (Fact.out : p.Prime).pos
  have hp1 := (Fact.out : p.Prime).one_lt
  unfold sexticTraceEuler sexticTraceNat
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => (i : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using congrArg ZMod.val hab
  · intro a _
    exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
  · intro i _
    dsimp
    let a := (i ^ 3 + (d % (p : ℤ)).toNat) % p
    have ha : a < p := Nat.mod_lt _ hp
    have hcast : (a : ZMod p) = (i : ZMod p) ^ 3 + (d : ZMod p) := by
      dsimp [a]
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_pow]
      have hz : 0 ≤ d % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
      have he := Int.toNat_of_nonneg hz
      congr 1
      calc
        (↑(d % (p : ℤ)).toNat : ZMod p) = (((d % (p : ℤ)).toNat : ℤ) : ZMod p) := by simp only [Int.cast_natCast]
        _ = (d : ZMod p) := by rw [he, ZMod.intCast_mod]
    have hzero : (a : ZMod p) = 0 ↔ a = 0 := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_zero] using congrArg ZMod.val h
      · intro h
        simp [h]
    have hone : boundedPow (a : ZMod p) 10 (p / 2) = 1 ↔ modPower p a 10 (p / 2) = 1 := by
      rw [← modPower_cast]
      constructor
      · intro h
        rw [← ZMod.val_one'' hp1.ne', ← h, ZMod.val_natCast_of_lt (modPower_lt hp _ _ _)]
      · intro h
        simp [h]
    change (if a = 0 then (0 : ℤ) else if modPower p a 10 (p / 2) = 1 then 1 else -1) =
      (if (i : ZMod p) ^ 3 + (d : ZMod p) = 0 then 0 else
        if boundedPow ((i : ZMod p) ^ 3 + (d : ZMod p)) 10 (p / 2) = 1 then 1 else -1)
    simp only [← hcast, hzero, hone]

/-- Determination of the residue by the three twists characters at a split prime. -/
theorem trace_residue_determined : ∀ r : Fin 9, (r.val = 1 ∨ r.val = 4 ∨ r.val = 7) →
    ∀ t u : Fin 18,
      ((4 * (r.val : ℤ) - (t.val : ℤ) ^ 2) % 9 = 0 ∨
        (4 * (r.val : ℤ) - (t.val : ℤ) ^ 2) % 9 = 3) →
      ((4 * (r.val : ℤ) - (u.val : ℤ) ^ 2) % 9 = 0 ∨
        (4 * (r.val : ℤ) - (u.val : ℤ) ^ 2) % 9 = 3) →
      t.val % 2 = u.val % 2 →
      t.val % 3 = u.val % 3 →
      ((4 * (r.val : ℤ) - (t.val : ℤ) ^ 2) % 9 = 0 ↔
        (4 * (r.val : ℤ) - (u.val : ℤ) ^ 2) % 9 = 0) →
      t = u := by decide

/-- The prescribed twists, in the order used in the finite checks. -/
def twists : Fin 10 → ℤ := ![2, 3, 4, 9, -1, -3, 6, 12, 18, 36]

/-- The exact finite claim tested at each split prime and twist. -/
def TwistResidueLaw (p : ℕ) [NeZero p] (d t : ℤ) : Prop :=
  let gap := (4 * (p : ℤ) - t ^ 2) % 9
  (gap = 0 ∨ gap = 3) ∧
    (gap = 0 ↔ boundedPow (4 * (d : ZMod p)) 10 ((p - 1) / 3) = 1) ∧
    (t % 2 = 0 ↔ boundedPow (d : ZMod p) 10 ((p - 1) / 3) = 1) ∧
    t % 3 = (if boundedPow (d : ZMod p) 10 (p / 2) = 1 then 2 else 1)

instance (p : ℕ) [NeZero p] (d t : ℤ) : Decidable (TwistResidueLaw p d t) := by
  unfold TwistResidueLaw
  infer_instance

/-- The executable and geometric versions of the law agree at good primes. -/
theorem all_twists_of_check (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hb : p < 1024)
    (h : ∀ j : Fin 10, TwistResidueLaw p (twists j) (sexticTraceNat p (twists j))) :
    ∀ j : Fin 10, TwistResidueLaw p (twists j) (sexticTrace p (twists j)) := by
  intro j
  rw [sexticTrace_eq_euler p hp hb, sexticTraceEuler_eq_nat]
  exact h j

#print axioms boundedPow_eq
#print axioms sexticTrace_eq_euler
#print axioms sexticTraceEuler_eq_nat
#print axioms trace_residue_determined
#print axioms all_twists_of_check
end Snowflake36a1
