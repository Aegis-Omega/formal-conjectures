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

import AegisLevelTwoV1
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# ZL-17: hexagram (Walsh) masks mod 64 and the characters mod 8

The six bits of an odd residue `a mod 64` are read as a hexagram, and a mask `s < 64` gives the
Walsh sign `walsh s a = (-1)^{popcount (s AND a)}`. On odd residues mod 64:

* exactly the masks `s ∈ {0, 2, 4, 6}` (the lower trigram with bit 0 cleared) are multiplicative
  (`lower_trigram_multiplicative`, `upper_not_multiplicative`, finite kernel `decide`);
* they are the four characters mod 8: `walsh 2 = χ₄`, `walsh 4 = χ₈'`, `walsh 6 = χ₈`
  (`walsh_two`, `walsh_four`, `walsh_six`);
* for the two odd ones the positivity route of ZL-12a/ZL-14 applies: `L(x, χ₄) ≠ 0` and
  `L(x, χ₈') ≠ 0` for every real `x > 0`, in particular at `x = 1/2` (`L_chi4_ne_zero`,
  `L_chi8'_ne_zero`). The even mask 6 (`χ₈`) is blocked by ZL-15.

So among the 64 hexagram signals only the lower trigram carries a character, which is why only
masks 2..7 have a predicted Chebyshev-bias mean. Under GRH that mean is `-(1 + 2·ord_{1/2} L)`;
the theorems here remove the zero-order term for masks 2 and 4. GRH itself is not used or proved,
and the numerical means are not formalized. RH is not proved.
-/

namespace AegisOmega.Hexagram
open Complex DirichletCharacter Finset
open AegisOmega.RealZeroFree AegisOmega.LevelTwo

/-- Parity of the six low bits. -/
def par (x : ℕ) : ℕ := (x ^^^ (x >>> 1) ^^^ (x >>> 2) ^^^ (x >>> 3) ^^^ (x >>> 4) ^^^ (x >>> 5)) % 2

/-- Walsh sign of mask `s` at residue `a`. -/
def walsh (s a : ℕ) : ℤ := if par (s &&& a) = 0 then 1 else -1

/-- Multiplicativity of mask `s` on odd residues `2i+1`, `2j+1` (a finite Boolean table). -/
def multCheck (s : ℕ) : Bool :=
  (List.range 32).all fun i => (List.range 32).all fun j =>
    walsh s ((2 * i + 1) * (2 * j + 1) % 64) == walsh s (2 * i + 1) * walsh s (2 * j + 1)

lemma multCheck_lower : ∀ s ∈ [0, 2, 4, 6], multCheck s = true := by decide +kernel

lemma multCheck_upper : ∀ s ∈ List.range 64, 8 ≤ s → multCheck s = false := by decide +kernel

lemma odd_eq {a : ℕ} (ho : a % 2 = 1) : a = 2 * (a / 2) + 1 := by omega

theorem lower_trigram_multiplicative {s a b : ℕ} (hs : s ∈ [0, 2, 4, 6]) (ha : a < 64)
    (hb : b < 64) (hao : a % 2 = 1) (hbo : b % 2 = 1) :
    walsh s (a * b % 64) = walsh s a * walsh s b := by
  have h := multCheck_lower s hs
  unfold multCheck at h
  have h1 := List.all_eq_true.1 h (a / 2) (List.mem_range.2 (by omega))
  have h2 := List.all_eq_true.1 h1 (b / 2) (List.mem_range.2 (by omega))
  rw [← odd_eq hao, ← odd_eq hbo] at h2
  exact beq_iff_eq.1 h2

theorem upper_not_multiplicative {s : ℕ} (hs : s < 64) (h8 : 8 ≤ s) :
    ∃ a < 64, ∃ b < 64, a % 2 = 1 ∧ b % 2 = 1 ∧ walsh s (a * b % 64) ≠ walsh s a * walsh s b := by
  by_contra hc
  push Not at hc
  have h := multCheck_upper s (List.mem_range.2 hs) h8
  have : multCheck s = true := by
    unfold multCheck
    refine List.all_eq_true.2 fun i hi => List.all_eq_true.2 fun j hj => ?_
    rw [List.mem_range] at hi hj
    exact beq_iff_eq.2 (hc _ (by omega) _ (by omega) (by omega) (by omega))
  simp [this] at h

theorem walsh_two : ∀ a < 64, a % 2 = 1 → walsh 2 a = ZMod.χ₄ a := by
  intro a ha ho; rw [ZMod.χ₄_nat_eq_if_mod_four]; revert a; decide +kernel

theorem walsh_four : ∀ a < 64, a % 2 = 1 → walsh 4 a = ZMod.χ₈' a := by
  intro a ha ho; rw [ZMod.χ₈'_nat_eq_if_mod_eight]; revert a; decide +kernel

theorem walsh_six : ∀ a < 64, a % 2 = 1 → walsh 6 a = ZMod.χ₈ a := by
  intro a ha ho; rw [ZMod.χ₈_nat_eq_if_mod_eight]; revert a; decide +kernel

lemma sum_Icc_eq_S {f : ℕ → ℤ} (h0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ Icc 1 n, f k = S f n := by
  induction n with
  | zero => simp [S, h0]
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih]; simp [S, sum_range_succ]

/-- Positivity transfer: a real-valued integer character with a finite partial-sum check. -/
lemma L_ne_zero_of_int {N : ℕ} [NeZero N] (ψ : MulChar (ZMod N) ℤ) (hN : 0 < N)
    (hne : ψ.ringHomComp (Int.castRingHom ℂ) ≠ 1)
    (hsum : ∑ k ∈ range N, ψ (k : ZMod N) = 0) (hb : ∀ k : ℕ, ψ (k : ZMod N) ≤ 1)
    (h0 : ψ ((0 : ℕ) : ZMod N) = 0)
    (hF : ∀ r < N, 0 ≤ S (fun k => ψ (k : ZMod N)) r) {x : ℝ} (hx : 0 < x) :
    LFunction (ψ.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ N) x ≠ 0 := by
  have hper : ∀ k : ℕ, ψ ((k + N : ℕ) : ZMod N) = ψ (k : ZMod N) := fun k => by
    push_cast; rw [ZMod.natCast_self, add_zero]
  have hbd := partial_bounds hN hper hsum hb hF
  have hre : ∀ n : ℕ, ∑ k ∈ Icc 1 n,
      ((ψ.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ N) k).re =
      (S (fun k => ψ (k : ZMod N)) n : ℝ) := by
    intro n; rw [← sum_Icc_eq_S h0]; push_cast
    exact sum_congr rfl fun k _ => by simp [MulChar.ringHomComp_apply]
  refine LFunction_ofReal_ne_zero hne (fun n => by simp [MulChar.ringHomComp_apply])
    (B := N) ?_ ?_ hx
  · intro n; rw [hre]; exact_mod_cast (hbd n).2
  · intro n; rw [hre]; exact_mod_cast (hbd n).1

lemma ringHomComp_ne_one {N : ℕ} (ψ : MulChar (ZMod N) ℤ) (u : (ZMod N)ˣ)
    (hu : ψ (u : ZMod N) = -1) : ψ.ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
  intro h
  have := congrArg (fun χ : MulChar (ZMod N) ℂ => χ (u : ZMod N)) h
  simp only [MulChar.ringHomComp_apply, hu, MulChar.one_apply u.isUnit] at this
  norm_num at this

/-- **ZL-17.** Mask 2 (`χ₄`): `L(x, χ₄) ≠ 0` for all real `x > 0`. -/
theorem L_chi4_ne_zero {x : ℝ} (hx : 0 < x) :
    LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) x ≠ 0 := by
  refine L_ne_zero_of_int ZMod.χ₄ (by norm_num)
    (ringHomComp_ne_one _ (ZMod.unitOfCoprime 3 (by norm_num)) (by decide))
    (by simp [sum_range_succ]) (fun k => ?_) (by decide) (by unfold S; decide) hx
  rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num

/-- **ZL-17.** Mask 4 (`χ₈'`): `L(x, χ₈') ≠ 0` for all real `x > 0`. -/
theorem L_chi8'_ne_zero {x : ℝ} (hx : 0 < x) :
    LFunction (ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 8) x ≠ 0 := by
  refine L_ne_zero_of_int ZMod.χ₈' (by norm_num)
    (ringHomComp_ne_one _ (ZMod.unitOfCoprime 5 (by norm_num)) (by decide))
    (by simp [sum_range_succ]) (fun k => ?_) (by decide) (by unfold S; decide) hx
  rw [ZMod.χ₈'_nat_eq_if_mod_eight]; split_ifs <;> norm_num

/-- At the centre of the critical strip. -/
theorem L_half_ne_zero :
    LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (1 / 2) ≠ 0 ∧
    LFunction (ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 8) (1 / 2) ≠ 0 := by
  have h := L_chi4_ne_zero (x := 1 / 2) (by norm_num)
  have h' := L_chi8'_ne_zero (x := 1 / 2) (by norm_num)
  push_cast at h h'
  exact ⟨h, h'⟩

end AegisOmega.Hexagram
