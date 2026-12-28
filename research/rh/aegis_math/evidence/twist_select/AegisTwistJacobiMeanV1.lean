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
import AegisTwistDetectV1

/-!
# AEGIS Ω TWIST-04: the tail masses are small on average over Jacobi symbols

Write `n°` for the odd part `ordCompl[2] n` of `n`. For `|α n| ≤ 1` and `v ≥ 1` let `θ_v` be the
theta series of parity `j` with the coefficients `α n (-v / n°)` (Jacobi symbol).

* `jacobiChar b`: the Jacobi symbol `(·/b)` as a Dirichlet character modulo `b`. It is not
  principal when `b` is odd and not a square (`jacobiChar_ne_one`): the Chinese remainder theorem
  gives `x` prime to `b` with `(x/b) = -1`.
* `norm_sum_jacobiSym_le`: Pólya–Vinogradov (TWIST-01) for the sums `∑_{v ≤ X} (-v/b)`.
* `sum_sq_thetaSeries_le`: `∑_{v ≤ T²} ‖θ_v(u)‖² ≤ C T² u ^ (-2 δ)` for `u ≥ 1 / T`. Expand the
  square: the pairs `(n, m)` with `(n m)°` a square are bounded trivially, with a summable
  majorant (`exists_summable_square_majorant`, built from the parametrisation
  `n = 2^a g x²`, `m = 2^b g y²`), and the others by Pólya–Vinogradov.
* `sum_tailMass_le`: the tail masses `J(θ_v, T)` of TWIST-03 add up to `≤ C T ^ (2 + δ)`.

The plan is the one of grh-lean's `QuadraticTwist` (Alpöge et al.); the statements and proofs here
are written for AEGIS and use no grh-lean constant.
-/

namespace AegisOmega.TwistDensity

open Complex MeasureTheory Set Filter Topology Finset
open AegisOmega.Twist
open scoped NumberTheorySymbols ComplexConjugate

noncomputable section

/-! ### The Jacobi symbol as a character -/

lemma jacobiSym_val_intCast (b : ℕ) [NeZero b] (a : ℤ) :
    jacobiSym ((a : ZMod b).val : ℤ) b = jacobiSym a b := by
  rw [ZMod.val_intCast]
  exact (jacobiSym.mod_left a b).symm

lemma intCast_val_eq (b : ℕ) [NeZero b] (x : ZMod b) : (((x.val : ℤ)) : ZMod b) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The Jacobi symbol `(·/b)` as a Dirichlet character modulo `b`. -/
def jacobiChar (b : ℕ) [NeZero b] : DirichletCharacter ℂ b where
  toFun x := ((jacobiSym (x.val : ℤ) b : ℤ) : ℂ)
  map_one' := by
    rw [← Int.cast_one (R := ZMod b), jacobiSym_val_intCast, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    have hxy : x * y = (((x.val : ℤ) * (y.val : ℤ) : ℤ) : ZMod b) := by
      rw [Int.cast_mul, intCast_val_eq, intCast_val_eq]
    rw [hxy, jacobiSym_val_intCast, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' x hx := by
    have hx' : ¬ (x.val).Coprime b := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    have h0 : jacobiSym (x.val : ℤ) b = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact hx'
    rw [h0, Int.cast_zero]

lemma jacobiChar_apply_int (b : ℕ) [NeZero b] (a : ℤ) :
    jacobiChar b (a : ZMod b) = ((jacobiSym a b : ℤ) : ℂ) := by
  show ((jacobiSym ((a : ZMod b).val : ℤ) b : ℤ) : ℂ) = _
  rw [jacobiSym_val_intCast]

/-- For `m` odd and not a square some `x` prime to `m` has `(x/m) = -1`. -/
lemma exists_coprime_jacobiSym_eq_neg_one {m : ℕ} (hodd : Odd m) (hsq : ¬IsSquare m) :
    ∃ x : ℕ, x.Coprime m ∧ jacobiSym x m = -1 := by
  have hm0 : 0 < m := hodd.pos
  obtain ⟨a, b, ha0, hb0, hab, hsf⟩ := Nat.sq_mul_squarefree_of_pos hm0
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact hsq ⟨b, by rw [← hab, mul_one, sq]⟩
  obtain ⟨p, hp, a', rfl⟩ := Nat.exists_prime_and_dvd ha1
  have : Fact p.Prime := ⟨hp⟩
  have ha'0 : a' ≠ 0 := fun h => by simp [h] at ha0
  have hpm : p ∣ m := ⟨b ^ 2 * a', by rw [← hab]; ring⟩
  have hp2 : p ≠ 2 := hodd.ne_two_of_dvd_nat hpm
  have hcop : p.Coprime a' := Nat.coprime_of_squarefree_mul hsf
  have hpa' : ¬ p ∣ a' := (Nat.Prime.coprime_iff_not_dvd hp).1 hcop
  have hch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨g, hg⟩ := quadraticChar_exists_neg_one hch
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have hpL : p.Coprime (ordCompl[p] m) := Nat.coprime_ordCompl hp hm0.ne'
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hpL g.val 1
  have hxg : (x : ZMod p) = g := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hx1, ZMod.natCast_zmod_val]
  have hxp : ¬ p ∣ x := by
    intro hdvd
    apply hg0
    rw [← hxg, (ZMod.natCast_eq_zero_iff x p).2 hdvd]
  have hxL : x.Coprime (ordCompl[p] m) := by
    rw [Nat.Coprime, Nat.ModEq.gcd_eq hx2, Nat.gcd_one_left]
  have hxm : x.Coprime m := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hxp).symm) hxL
  refine ⟨x, hxm, ?_⟩
  have : NeZero b := ⟨hb0.ne'⟩
  have hbm : b ∣ m := ⟨b * (p * a'), by rw [← hab]; ring⟩
  have hxb : x.Coprime b := Nat.Coprime.coprime_dvd_right hbm hxm
  have hJb : jacobiSym x b ^ 2 = 1 := by
    have hne : jacobiSym x b ≠ 0 := by
      rw [Ne, jacobiSym.eq_zero_iff_not_coprime, not_not, Int.gcd_natCast_natCast]
      exact hxb
    rcases jacobiSym.trichotomy x b with h | h | h
    · exact absurd h hne
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hJp : jacobiSym x p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    simp only [legendreSym, Int.cast_natCast, hxg, hg]
  have hJa' : jacobiSym x a' = 1 := by
    have ha'L : a' ∣ ordCompl[p] m :=
      Nat.dvd_ordCompl_of_dvd_not_dvd ⟨b ^ 2 * p, by rw [← hab]; ring⟩ hpa'
    have hmod : x % a' = 1 % a' := Nat.ModEq.of_dvd ha'L hx2
    have hmodZ : (x : ℤ) % (a' : ℤ) = (1 : ℤ) % (a' : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hmod
      rwa [Int.natCast_mod, Int.natCast_mod, Nat.cast_one] at this
    rw [jacobiSym.mod_left' hmodZ, jacobiSym.one_left]
  rw [← hab, jacobiSym.mul_right' _ (pow_ne_zero 2 hb0.ne') (mul_ne_zero hp.ne_zero ha'0),
    jacobiSym.pow_right, hJb, jacobiSym.mul_right' _ hp.ne_zero ha'0, hJp, hJa']
  norm_num

/-- For `m` odd and not a square the character `(·/m)` is not principal. -/
lemma jacobiChar_ne_one {m : ℕ} [NeZero m] (hodd : Odd m) (hsq : ¬IsSquare m) :
    jacobiChar m ≠ 1 := by
  obtain ⟨x, hxm, hJ⟩ := exists_coprime_jacobiSym_eq_neg_one hodd hsq
  intro h
  have hu : IsUnit (x : ZMod m) := (ZMod.isUnit_iff_coprime x m).2 hxm
  have h1 : jacobiChar m (x : ZMod m) = (1 : DirichletCharacter ℂ m) (x : ZMod m) := by rw [h]
  rw [MulChar.one_apply hu] at h1
  have h2 := jacobiChar_apply_int m (x : ℤ)
  rw [Int.cast_natCast, hJ] at h2
  rw [h2] at h1
  norm_num at h1

/-- Pólya–Vinogradov for Jacobi symbols: for `m` odd and not a square,
`|∑_{0 < v ≤ X} (-v/m)| ≤ 2 √m (1 + log m)`. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (hodd : Odd m) (hsq : ¬IsSquare m) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, ((jacobiSym (-(v : ℤ)) m : ℤ) : ℂ)‖ ≤
      2 * √(m : ℝ) * (1 + Real.log m) := by
  have : NeZero m := ⟨hodd.pos.ne'⟩
  have h : ∀ v : ℕ, ((jacobiSym (-(v : ℤ)) m : ℤ) : ℂ) =
      jacobiChar m (-1) * jacobiChar m (v : ZMod m) := by
    intro v
    rw [← map_mul, ← jacobiChar_apply_int]
    congr 1
    push_cast
    ring
  simp_rw [h, ← Finset.mul_sum, norm_mul]
  calc ‖jacobiChar m (-1)‖ * ‖∑ v ∈ Ioc 0 X, jacobiChar m (v : ZMod m)‖
      ≤ 1 * (2 * √(m : ℝ) * (1 + Real.log m)) :=
        mul_le_mul (DirichletCharacter.norm_le_one _ _)
          (polya_vinogradov (jacobiChar_ne_one hodd hsq) X) (norm_nonneg _) zero_le_one
    _ = 2 * √(m : ℝ) * (1 + Real.log m) := one_mul _

lemma odd_ordCompl_two {n : ℕ} (hn : n ≠ 0) : Odd (ordCompl[2] n) :=
  Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hn)

/-- For `N ≠ 0` with `N°` not a square: `|∑_{v ≤ X} (-v/N°)| ≤ 2 (1 + 2/δ) N ^ (1/2 + δ/2)`. -/
lemma norm_sum_jacobiSym_ordCompl_le {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : N ≠ 0)
    (hsq : ¬IsSquare (ordCompl[2] N)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, ((jacobiSym (-(v : ℤ)) (ordCompl[2] N) : ℤ) : ℂ)‖ ≤
      2 * (1 + 2 / δ) * (N : ℝ) ^ (1 / 2 + δ / 2) := by
  have hodd := odd_ordCompl_two hN
  have hle : ((ordCompl[2] N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.ordCompl_le N 2
  have hpos1 : (1 : ℝ) ≤ ((ordCompl[2] N : ℕ) : ℝ) := by exact_mod_cast hodd.pos
  have hpos : (0 : ℝ) < ((ordCompl[2] N : ℕ) : ℝ) := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  refine (norm_sum_jacobiSym_le hodd hsq X).trans ?_
  have hsqrt : √((ordCompl[2] N : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow hpos.le hle (by norm_num)
  have hlog : 1 + Real.log ((ordCompl[2] N : ℕ) : ℝ) ≤ (1 + 2 / δ) * (N : ℝ) ^ (δ / 2) := by
    have h1 : Real.log ((ordCompl[2] N : ℕ) : ℝ) ≤ Real.log N := Real.log_le_log hpos hle
    have h2 : Real.log N ≤ (N : ℝ) ^ (δ / 2) / (δ / 2) :=
      Real.log_le_rpow_div (by linarith) (by linarith)
    have h3 : 1 ≤ (N : ℝ) ^ (δ / 2) := Real.one_le_rpow hN1 (by linarith)
    have h4 : (N : ℝ) ^ (δ / 2) / (δ / 2) = (2 / δ) * (N : ℝ) ^ (δ / 2) := by
      field_simp
    nlinarith
  have hl0 : 0 ≤ 1 + Real.log ((ordCompl[2] N : ℕ) : ℝ) := by
    have := Real.log_nonneg hpos1
    linarith
  calc 2 * √((ordCompl[2] N : ℕ) : ℝ) * (1 + Real.log ((ordCompl[2] N : ℕ) : ℝ))
      ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((1 + 2 / δ) * (N : ℝ) ^ (δ / 2)) := by
        have h5 : 0 ≤ 2 * √((ordCompl[2] N : ℕ) : ℝ) := by positivity
        have h6 := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 2)
        exact mul_le_mul h6 hlog hl0 (by positivity)
    _ = 2 * (1 + 2 / δ) * (N : ℝ) ^ (1 / 2 + δ / 2) := by
        rw [Real.rpow_add (by linarith)]
        ring

/-! ### Decay of the weight -/

lemma rpow_le_mul_exp {A x : ℝ} (hA : 0 < A) (hx : 0 < x) : x ^ A ≤ A ^ A * Real.exp x := by
  have h1 : (x / A) ^ A ≤ Real.exp x := by
    rw [Real.rpow_def_of_pos (div_pos hx hA)]
    apply Real.exp_le_exp.2
    have h2 := Real.log_le_sub_one_of_pos (div_pos hx hA)
    have h3 : Real.log (x / A) * A ≤ (x / A - 1) * A := mul_le_mul_of_nonneg_right h2 hA.le
    have h4 : (x / A - 1) * A = x - A := by field_simp
    linarith
  have hAA : 0 < A ^ A := Real.rpow_pos_of_pos hA A
  calc x ^ A = A ^ A * (x / A) ^ A := by
        rw [Real.div_rpow hx.le hA.le]
        field_simp
    _ ≤ A ^ A * Real.exp x := mul_le_mul_of_nonneg_left h1 hAA.le

lemma abs_gaussianMonomial_le_rpow (j : Fin 2) {A : ℝ} (hA : 0 < A) {x : ℝ} (hx : 0 < x) :
    |gaussianMonomial j x| ≤ 3 * A ^ A * x ^ (-A) := by
  have h0 : |gaussianMonomial j x| ≤ 3 * Real.exp (-x) := by
    have h := norm_gaussianMonomial_le (j := j) hx.le
    rw [Real.norm_eq_abs] at h
    have he1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    nlinarith
  have h1 := rpow_le_mul_exp hA hx
  have hxA : 0 < x ^ A := Real.rpow_pos_of_pos hx A
  have h2 : Real.exp (-x) ≤ A ^ A * x ^ (-A) := by
    rw [Real.rpow_neg hx.le, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hxA]
    rw [← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos x)]
    linarith
  linarith

lemma mul_abs_gaussianMonomial_le (j : Fin 2) {A : ℝ} (hA : 0 < A) {u : ℝ} (hu : 0 < u)
    (n m : ℕ+) :
    u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| ≤
      (3 * A ^ A) ^ 2 * u ^ (1 - 2 * A) * (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-A) := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hm : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have h1 := abs_gaussianMonomial_le_rpow j hA (mul_pos hn hu)
  have h2 := abs_gaussianMonomial_le_rpow j hA (mul_pos hm hu)
  calc u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)|
      ≤ u * (3 * A ^ A * (((n : ℕ) : ℝ) * u) ^ (-A)) *
          (3 * A ^ A * (((m : ℕ) : ℝ) * u) ^ (-A)) := by
        have hu0 := hu.le
        have ha0 := abs_nonneg (gaussianMonomial j ((n : ℕ) * u))
        have hb0 : 0 ≤ 3 * A ^ A * (((n : ℕ) : ℝ) * u) ^ (-A) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hu0) h2 (abs_nonneg _)
          (mul_nonneg hu0 hb0)
    _ = (3 * A ^ A) ^ 2 * u ^ (1 - 2 * A) * (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-A) := by
        rw [Real.mul_rpow hn.le hu.le, Real.mul_rpow hm.le hu.le, Real.mul_rpow hn.le hm.le,
          show (1 - 2 * A) = 1 + (-A) + (-A) by ring, Real.rpow_add hu, Real.rpow_add hu,
          Real.rpow_one]
        ring

/-! ### A summable majorant on the pairs with `(n m)°` a square -/

lemma rpow_param_eq {σ : ℝ} (a b g x y : ℕ) :
    (((2 ^ a * g * x ^ 2 : ℕ) : ℝ) * ((2 ^ b * g * y ^ 2 : ℕ) : ℝ)) ^ (-σ) =
      ((2 : ℝ) ^ (-σ)) ^ a * (((2 : ℝ) ^ (-σ)) ^ b * ((g : ℝ) ^ (-2 * σ) *
        ((x : ℝ) ^ (-2 * σ) * (y : ℝ) ^ (-2 * σ)))) := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hpow : ∀ (c : ℝ) (k : ℕ), 0 ≤ c → (c ^ k) ^ (-σ) = (c ^ (-σ)) ^ k := by
    intro c k hc
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, mul_comm, Real.rpow_mul hc, Real.rpow_natCast]
  have hsq : ∀ c : ℝ, 0 ≤ c → (c ^ 2) ^ (-σ) = c ^ (-2 * σ) := by
    intro c hc
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc]
    norm_num
  push_cast
  have e : (2 : ℝ) ^ a * g * x ^ 2 * (2 ^ b * g * y ^ 2) =
      2 ^ a * (2 ^ b * (g ^ 2 * (x ^ 2 * y ^ 2))) := by ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
    (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), hpow 2 a h2, hpow 2 b h2, hsq g hg, hsq x hx,
    hsq y hy]

/-- For `σ > 1/2` the terms `(n m) ^ (-σ)` of the pairs with `(n m)°` a square have a summable
nonnegative majorant. -/
lemma exists_summable_square_majorant {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] ((n : ℕ) * (m : ℕ))) →
        (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-σ) ≤ W (n, m) := by
  set r : ℝ := (2 : ℝ) ^ (-σ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeo : Summable fun a : ℕ => r ^ a := summable_geometric_of_lt_one hr0 hr1
  have hzeta : Summable fun g : ℕ => ((g : ℝ) ^ (-2 * σ)) := Real.summable_nat_rpow.2 (by linarith)
  have hz0 : 0 ≤ fun g : ℕ => ((g : ℝ) ^ (-2 * σ)) := fun g => by
    simp only [Pi.zero_apply]; positivity
  have hg0 : 0 ≤ fun a : ℕ => r ^ a := fun a => by simp only [Pi.zero_apply]; positivity
  let F : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun t =>
    r ^ t.1 * (r ^ t.2.1 * ((t.2.2.1 : ℝ) ^ (-2 * σ) *
      ((t.2.2.2.1 : ℝ) ^ (-2 * σ) * (t.2.2.2.2 : ℝ) ^ (-2 * σ))))
  have hF0 : ∀ t, 0 ≤ F t := fun t => by positivity
  have hFs : Summable F := by
    have h3 : Summable fun t : ℕ × ℕ => ((t.1 : ℝ) ^ (-2 * σ)) * ((t.2 : ℝ) ^ (-2 * σ)) :=
      hzeta.mul_of_nonneg hzeta hz0 hz0
    have h3' : 0 ≤ fun t : ℕ × ℕ => ((t.1 : ℝ) ^ (-2 * σ)) * ((t.2 : ℝ) ^ (-2 * σ)) :=
      fun t => by simp only [Pi.zero_apply]; positivity
    have h4 := hzeta.mul_of_nonneg h3 hz0 h3'
    have h4' : 0 ≤ fun t : ℕ × ℕ × ℕ =>
        ((t.1 : ℝ) ^ (-2 * σ)) * (((t.2.1 : ℝ) ^ (-2 * σ)) * ((t.2.2 : ℝ) ^ (-2 * σ))) :=
      fun t => by simp only [Pi.zero_apply]; positivity
    have h5 := hgeo.mul_of_nonneg h4 hg0 h4'
    have h5' : 0 ≤ fun t : ℕ × ℕ × ℕ × ℕ => r ^ t.1 * (((t.2.1 : ℝ) ^ (-2 * σ)) *
        (((t.2.2.1 : ℝ) ^ (-2 * σ)) * ((t.2.2.2 : ℝ) ^ (-2 * σ)))) :=
      fun t => by simp only [Pi.zero_apply]; positivity
    exact hgeo.mul_of_nonneg h5 hg0 h5'
  let P : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ+ × ℕ+ := fun t =>
    (Nat.toPNat' (2 ^ t.1 * t.2.2.1 * t.2.2.2.1 ^ 2),
      Nat.toPNat' (2 ^ t.2.1 * t.2.2.1 * t.2.2.2.2 ^ 2))
  refine ⟨fun p => ∑' t : P ⁻¹' {p}, F t, (hFs.hasSum.tsum_fiberwise P).summable,
    fun p => tsum_nonneg fun t => hF0 t, fun n m hsq => ?_⟩
  -- Decompose `n = 2^a n°`, `m = 2^b m°`, `n° = g x²`, `m° = g y²`.
  have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
  have hm0 : (m : ℕ) ≠ 0 := m.ne_zero
  set n' := ordCompl[2] (n : ℕ) with hn'
  set m' := ordCompl[2] (m : ℕ) with hm'
  have hn'0 : 0 < n' := Nat.ordCompl_pos 2 hn0
  have hm'0 : 0 < m' := Nat.ordCompl_pos 2 hm0
  rw [Nat.ordCompl_mul] at hsq
  obtain ⟨s, hs⟩ := hsq
  have hs' : n' * m' = s * s := hs
  have hgpos : 0 < Nat.gcd n' m' := Nat.gcd_pos_of_pos_left _ hn'0
  obtain ⟨g, x', y', hg, hcop, hxg, hyg⟩ := Nat.exists_coprime' hgpos
  -- `x' y'` is a square.
  have hgs : g ∣ s := by
    rw [← Nat.pow_dvd_pow_iff (two_ne_zero)]
    exact ⟨x' * y', by rw [sq, sq, ← hs', hxg, hyg]; ring⟩
  obtain ⟨s', rfl⟩ := hgs
  have hxy : x' * y' = s' ^ 2 := by
    have h1 : g ^ 2 * (x' * y') = g ^ 2 * s' ^ 2 := by
      calc g ^ 2 * (x' * y') = (x' * g) * (y' * g) := by ring
        _ = n' * m' := by rw [hxg, hyg]
        _ = (g * s') * (g * s') := hs'
        _ = g ^ 2 * s' ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h1
  have hunit : IsUnit (gcd x' y') := by
    rw [gcd_eq_nat_gcd, Nat.isUnit_iff]
    exact hcop
  obtain ⟨x, hx⟩ := exists_eq_pow_of_mul_eq_pow hunit hxy
  have hunit' : IsUnit (gcd y' x') := by
    rw [gcd_eq_nat_gcd, Nat.isUnit_iff]
    exact hcop.symm
  obtain ⟨y, hy⟩ := exists_eq_pow_of_mul_eq_pow hunit' (by rw [mul_comm]; exact hxy)
  set a := (n : ℕ).factorization 2
  set b := (m : ℕ).factorization 2
  have hn_eq : (n : ℕ) = 2 ^ a * g * x ^ 2 := by
    rw [mul_assoc, ← hx, mul_comm g, ← hxg]
    exact (Nat.ordProj_mul_ordCompl_eq_self (n : ℕ) 2).symm
  have hm_eq : (m : ℕ) = 2 ^ b * g * y ^ 2 := by
    rw [mul_assoc, ← hy, mul_comm g, ← hyg]
    exact (Nat.ordProj_mul_ordCompl_eq_self (m : ℕ) 2).symm
  have hPt : P (a, b, g, x, y) = (n, m) := by
    simp only [P]
    rw [← hn_eq, ← hm_eq, PNat.coe_toPNat', PNat.coe_toPNat']
  have hval : (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-σ) = F (a, b, g, x, y) := by
    rw [hn_eq, hm_eq]
    exact rpow_param_eq a b g x y
  rw [hval]
  exact (hFs.subtype _).le_tsum (⟨(a, b, g, x, y), hPt⟩ : P ⁻¹' {(n, m)})
    (fun t _ => hF0 t)

/-! ### The mean square -/

/-- The term of a pair `(n, m)` in the expanded mean square is `≤ M(n, m) T² u ^ (-2 δ)` with a
summable `M`. -/
lemma exists_summable_pair_bound (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
            ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨W, hW, hW0, hWge⟩ := exists_summable_square_majorant (σ := 1 / 2 + δ) (by linarith)
  set A₁ : ℝ := 1 / 2 + δ
  set A₂ : ℝ := 3 / 2 + δ
  set C₁ : ℝ := (3 * A₁ ^ A₁) ^ 2
  set C₂ : ℝ := (3 * A₂ ^ A₂) ^ 2 * (2 * (1 + 2 / δ))
  have hzeta : Summable fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-1 - δ / 2) :=
    (summable_pnat_iff_summable_nat (f := fun n : ℕ => (n : ℝ) ^ (-1 - δ / 2))).2
      (Real.summable_nat_rpow.2 (by linarith))
  have hzeta0 : 0 ≤ fun n : ℕ+ => ((n : ℕ) : ℝ) ^ (-1 - δ / 2) := fun n => by
    simp only [Pi.zero_apply]; positivity
  refine ⟨fun p => C₁ * W p + C₂ * (((p.1 : ℕ) : ℝ) ^ (-1 - δ / 2) *
      ((p.2 : ℕ) : ℝ) ^ (-1 - δ / 2)),
    (hW.mul_left C₁).add ((hzeta.mul_of_nonneg hzeta hzeta0 hzeta0).mul_left C₂),
    fun T hT u hu n m => ?_⟩
  have hu0 : 0 < u := (inv_pos.2 hT).trans_le hu
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hm : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hW0' : 0 ≤ W (n, m) := hW0 _
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := by positivity
  have hT2 : 0 ≤ T ^ 2 * u ^ (-2 * δ) := by positivity
  have hpair0 : 0 ≤ u * |gaussianMonomial j ((n : ℕ) * u)| *
      |gaussianMonomial j ((m : ℕ) * u)| := by positivity
  by_cases hsq : IsSquare (ordCompl[2] ((n : ℕ) * (m : ℕ)))
  · have htriv : ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
        ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖ ≤ T ^ 2 := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊,
          ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖ ≤ 1 := by
        intro v _
        rcases jacobiSym.trichotomy (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) with h | h | h <;>
          rw [h] <;> simp
      refine (Finset.sum_le_sum hle).trans ?_
      simp only [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
      exact Nat.floor_le (sq_nonneg T)
    have hw := mul_abs_gaussianMonomial_le j (A := A₁) (by positivity) hu0 n m
    have hwW : ((((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-A₁)) ≤ W (n, m) := hWge n m hsq
    have hexp : u ^ (1 - 2 * A₁) = u ^ (-2 * δ) := by congr 1; ring
    calc u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
            ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖
        ≤ (C₁ * u ^ (1 - 2 * A₁) * W (n, m)) * T ^ 2 := by
          refine mul_le_mul (hw.trans ?_) htriv (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hwW (by positivity)
      _ = C₁ * W (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by rw [hexp]; ring
      _ ≤ (C₁ * W (n, m) + C₂ * (((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2))) *
          (T ^ 2 * u ^ (-2 * δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hT2
          have : 0 ≤ C₂ * (((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2)) := by
            positivity
          linarith
  · have hNm : (n : ℕ) * (m : ℕ) ≠ 0 := mul_ne_zero n.ne_zero m.ne_zero
    have hpv := norm_sum_jacobiSym_ordCompl_le hδ hNm hsq ⌊T ^ 2⌋₊
    push_cast at hpv
    have hw := mul_abs_gaussianMonomial_le j (A := A₂) (by positivity) hu0 n m
    have hu2 : u ^ (-2 : ℝ) ≤ T ^ 2 := by
      rw [Real.rpow_neg hu0.le, Real.rpow_two]
      have : T⁻¹ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (inv_pos.2 hT).le hu 2
      rw [inv_pow] at this
      calc (u ^ 2)⁻¹ ≤ ((T ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) this
        _ = T ^ 2 := inv_inv _
    have hnm : 0 < ((n : ℕ) : ℝ) * ((m : ℕ) : ℝ) := mul_pos hn hm
    have hcomb : (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-A₂) *
        (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (1 / 2 + δ / 2) =
        ((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add hnm, Real.mul_rpow hn.le hm.le]
      congr 2 <;> ring
    have hsplit : u ^ (1 - 2 * A₂) = u ^ (-2 : ℝ) * u ^ (-2 * δ) := by
      rw [← Real.rpow_add hu0]; congr 1; ring
    calc u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| *
          ‖∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊,
            ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖
        ≤ ((3 * A₂ ^ A₂) ^ 2 * u ^ (1 - 2 * A₂) * (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (-A₂)) *
          (2 * (1 + 2 / δ) * (((n : ℕ) : ℝ) * ((m : ℕ) : ℝ)) ^ (1 / 2 + δ / 2)) :=
          mul_le_mul hw hpv (norm_nonneg _) (by positivity)
      _ = C₂ * (((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2)) *
          (u ^ (-2 : ℝ) * u ^ (-2 * δ)) := by
          rw [← hcomb, hsplit]; ring
      _ ≤ C₂ * (((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2)) *
          (T ^ 2 * u ^ (-2 * δ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hu2 (by positivity)
      _ ≤ (C₁ * W (n, m) + C₂ * (((n : ℕ) : ℝ) ^ (-1 - δ / 2) * ((m : ℕ) : ℝ) ^ (-1 - δ / 2))) *
          (T ^ 2 * u ^ (-2 * δ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hT2
          have : 0 ≤ C₁ * W (n, m) := by positivity
          linarith

lemma norm_mul_jacobiSym_le {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  have hJ : ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (-(v : ℤ)) (ordCompl[2] n) with h | h | h <;> rw [h] <;> simp
  calc ‖α n‖ * ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 * 1 :=
        mul_le_mul (hα n) hJ (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The square of a theta series as a double series. -/
lemma hasSum_mul_conj_thetaSeries (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {u : ℝ}
    (hu : 0 < u) :
    HasSum (fun p : ℕ+ × ℕ+ => ((√u : ℂ) * (c p.1 * (gaussianMonomial j ((p.1 : ℕ) * u) : ℂ))) *
        conj ((√u : ℂ) * (c p.2 * (gaussianMonomial j ((p.2 : ℕ) * u) : ℂ))))
      (thetaSeries j c u * conj (thetaSeries j c u)) := by
  have hs := (summable_and_norm_gaussianTheta_le (j := j) hc hu).1
  have ha : HasSum (fun n : ℕ+ => (√u : ℂ) * (c n * (gaussianMonomial j ((n : ℕ) * u) : ℂ)))
      (thetaSeries j c u) := by
    rw [thetaSeries_apply, gaussianTheta_apply]
    exact hs.hasSum.mul_left (√u : ℂ)
  have hb := Complex.hasSum_conj'.2 ha
  have hn1 := ha.summable.norm
  have hn2 := hb.summable.norm
  have hm := summable_mul_of_summable_norm hn1 hn2
  have h := HasSum.mul ha hb hm
  exact h

lemma mul_conj_eq_ofReal_norm_sq (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj', Complex.ofReal_pow]

lemma mul_star_mul_eq {r : ℝ} (hr : 0 ≤ r) (x y : ℂ) (J K : ℤ) (p q : ℝ) :
    ((√r : ℂ) * (x * (J : ℂ) * (p : ℂ))) * conj ((√r : ℂ) * (y * (K : ℂ) * (q : ℂ))) =
      x * conj y * ((r * p * q : ℝ) : ℂ) * ((J * K : ℤ) : ℂ) := by
  have h : (√r : ℂ) * (√r : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  simp only [map_mul, Complex.conj_ofReal, map_intCast]
  push_cast
  linear_combination (x * (starRingEnd ℂ) y * (J : ℂ) * (K : ℂ) * (p : ℂ) * (q : ℂ)) * h

lemma jacobiSym_ordCompl_mul (v : ℕ) (n m : ℕ+) :
    jacobiSym (-(v : ℤ)) (ordCompl[2] (n : ℕ)) * jacobiSym (-(v : ℤ)) (ordCompl[2] (m : ℕ)) =
      jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) := by
  rw [Nat.ordCompl_mul]
  exact (jacobiSym.mul_right' _ (Nat.ordCompl_pos 2 n.ne_zero).ne'
    (Nat.ordCompl_pos 2 m.ne_zero).ne').symm

lemma norm_sum_pair_le (j : Fin 2) {α : ℕ → ℂ} (hα : ∀ n, ‖α n‖ ≤ 1) {u : ℝ} (hu : 0 < u)
    (X : ℕ) (n m : ℕ+) :
    ‖∑ v ∈ Finset.Ioc 0 X, ((√u : ℂ) * (α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] (n : ℕ)) : ℤ) : ℂ) *
        (gaussianMonomial j ((n : ℕ) * u) : ℂ))) *
      conj ((√u : ℂ) * (α m * ((jacobiSym (-(v : ℤ)) (ordCompl[2] (m : ℕ)) : ℤ) : ℂ) *
        (gaussianMonomial j ((m : ℕ) * u) : ℂ)))‖ ≤
    u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| *
      ‖∑ v ∈ Finset.Ioc 0 X, ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖ := by
  rw [Finset.sum_congr rfl fun v _ => mul_star_mul_eq hu.le _ _ _ _ _ _, ← Finset.mul_sum,
    Finset.sum_congr rfl fun v _ => by rw [jacobiSym_ordCompl_mul v n m]]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_mul, abs_of_pos hu]
  have h1 : ‖α n‖ * ‖α m‖ ≤ 1 := by
    have := mul_le_mul (hα n) (hα m) (norm_nonneg _) zero_le_one
    linarith
  have hS : 0 ≤ u * |gaussianMonomial j ((n : ℕ) * u)| * |gaussianMonomial j ((m : ℕ) * u)| *
      ‖∑ v ∈ Finset.Ioc 0 X,
        ((jacobiSym (-(v : ℤ)) (ordCompl[2] ((n : ℕ) * (m : ℕ))) : ℤ) : ℂ)‖ := by positivity
  linarith [mul_le_mul_of_nonneg_right h1 hS]

/-- **Mean value.** For `δ > 0` there is `C` with
`∑_{1 ≤ v ≤ T²} ‖θ_v(u)‖² ≤ C T² u ^ (-2 δ)` for `T > 0`, `u ≥ 1 / T` and `|α n| ≤ 1`, where
`θ_v` is the theta series of parity `j` with the coefficients `α n (-v / n°)`. -/
theorem sum_sq_thetaSeries_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨M, hM, hMge⟩ := exists_summable_pair_bound j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα => ?_⟩
  have hu0 : 0 < u := (inv_pos.2 hT).trans_le hu
  have hexp := hasSum_sum (s := Finset.Ioc 0 ⌊T ^ 2⌋₊) fun v _ =>
    hasSum_mul_conj_thetaSeries j (c := fun n : ℕ =>
      α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) (norm_mul_jacobiSym_le hα v) hu0
  beta_reduce at hexp
  have hfin := hexp.norm_le_of_bounded (hM.hasSum.mul_right (T ^ 2 * u ^ (-2 * δ)))
    fun p => (norm_sum_pair_le j hα hu0 ⌊T ^ 2⌋₊ p.1 p.2).trans (hMge T hT u hu p.1 p.2)
  have heq : ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, thetaSeries j (fun n : ℕ =>
        α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u *
        conj (thetaSeries j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u) =
      ((∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, ‖thetaSeries j (fun n : ℕ =>
        α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun v _ => mul_conj_eq_ofReal_norm_sq _
  rw [heq, Complex.norm_real, Real.norm_eq_abs] at hfin
  exact (le_abs_self _).trans hfin

/-- For `δ > 0` there is `C` with `∑_{1 ≤ v ≤ T²} ∫_{u > 1/T} ‖θ_v(u)‖ du / u ≤ C T ^ (2 + δ)`,
by Cauchy–Schwarz over `v` and the mean value. -/
lemma sum_integral_norm_thetaSeries_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ / u ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_sq_thetaSeries_le j hδ
  refine ⟨√(max C 0) / δ, fun T hT α hα => ?_⟩
  set θ : ℕ → ℝ → ℂ := fun v => thetaSeries j (fun n : ℕ =>
    α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) with hθ
  have hc1 : ∀ v n, ‖α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
    intro v n
    rw [norm_mul]
    have hJ : ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (-(v : ℤ)) (ordCompl[2] n) with h | h | h <;> rw [h] <;> simp
    calc ‖α n‖ * ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (hα n) hJ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint : ∀ v, IntegrableOn (fun u => ‖θ v u‖ / u) (Ioi T⁻¹) := fun v =>
    integrableOn_norm_thetaSeries_div (hc1 v) (inv_pos.2 hT)
  have hmean : ∀ u, T⁻¹ < u → ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ≤
      √(max C 0) * T ^ 2 * u ^ (-δ) := by
    intro u hu
    have hu0 : 0 < u := (inv_pos.2 hT).trans hu
    have hcs := sq_sum_le_card_mul_sum_sq (s := Ioc 0 ⌊T ^ 2⌋₊) (f := fun v => ‖θ v u‖)
    rw [Nat.card_Ioc, Nat.sub_zero] at hcs
    have hfl : ((⌊T ^ 2⌋₊ : ℕ) : ℝ) ≤ T ^ 2 := Nat.floor_le (sq_nonneg T)
    have hsq := hC T hT u hu.le α hα
    have hS0 : 0 ≤ ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ^ 2 := by positivity
    have hbound : (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖) ^ 2 ≤
        (√(max C 0) * T ^ 2 * u ^ (-δ)) ^ 2 := by
      calc (∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖) ^ 2
          ≤ (⌊T ^ 2⌋₊ : ℝ) * ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ ^ 2 := hcs
        _ ≤ T ^ 2 * (max C 0 * (T ^ 2 * u ^ (-2 * δ))) := by
            refine mul_le_mul hfl (hsq.trans ?_) hS0 (by positivity)
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = (√(max C 0) * T ^ 2 * u ^ (-δ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_max_right _ _), ← Real.rpow_natCast
              (u ^ (-δ)), ← Real.rpow_mul hu0.le]
            norm_num
            ring_nf
    exact abs_le_of_sq_le_sq' hbound (by positivity) |>.2 |>.trans (le_refl _)
  calc ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ∫ u in Ioi T⁻¹, ‖θ v u‖ / u
      = ∫ u in Ioi T⁻¹, ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, ‖θ v u‖ / u :=
        (integral_finsetSum _ fun v _ => hint v).symm
    _ ≤ ∫ u in Ioi T⁻¹, √(max C 0) * T ^ 2 * u ^ (-δ - 1) := by
        refine setIntegral_mono_on (integrable_finsetSum _ fun v _ => hint v)
          ((integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)).const_mul _)
          measurableSet_Ioi fun u (hu : T⁻¹ < u) => ?_
        have hu0 : 0 < u := (inv_pos.2 hT).trans hu
        rw [← Finset.sum_div, Real.rpow_sub_one hu0.ne', ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hmean u hu) hu0.le
    _ = √(max C 0) / δ * T ^ (2 + δ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (inv_pos.2 hT)]
        have h1 : (T⁻¹) ^ (-δ - 1 + 1) = T ^ δ := by
          rw [show -δ - 1 + 1 = -δ by ring, Real.inv_rpow hT.le, Real.rpow_neg hT.le, inv_inv]
        rw [h1, show (-δ - 1 + 1 : ℝ) = -δ by ring, neg_div_neg_eq, Real.rpow_add hT,
          Real.rpow_two]
        ring

/-- **The tail masses on average.** For `δ > 0` there is `C` with
`∑_{1 ≤ v ≤ T²} J(α (-v/·°), T) ≤ C T ^ (2 + δ)` for `T > 0` and `|α n| ≤ 1`. -/
theorem sum_tailMass_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T ^ 2⌋₊, tailMass j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_integral_norm_thetaSeries_le j hδ
  refine ⟨C + C, fun T hT α hα => ?_⟩
  have hc1 : ∀ v n, ‖α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
    intro v n
    rw [norm_mul]
    have hJ : ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (-(v : ℤ)) (ordCompl[2] n) with h | h | h <;> rw [h] <;> simp
    calc ‖α n‖ * ‖((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)‖ ≤ 1 * 1 :=
          mul_le_mul (hα n) hJ (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hαμ : ∀ n, ‖α n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := norm_mul_moebius_le_one hα
  have hswap : ∀ v : ℕ, (fun n : ℕ => α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ) *
      (ArithmeticFunction.moebius n : ℂ)) = (fun n : ℕ => (α n * (ArithmeticFunction.moebius n : ℂ)) *
      ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) := by
    intro v; funext n; ring
  have h1 := hC T hT α hα
  have h2 := hC T hT (fun n => α n * (ArithmeticFunction.moebius n : ℂ)) hαμ
  calc ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, tailMass j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T
      = ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, ((∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ / u) +
          ∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ => (α n * (ArithmeticFunction.moebius n : ℂ)) *
            ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ / u) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [tailMass_eq (j := j) (hc1 v) hT, hswap v]
    _ = (∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, ∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ =>
          α n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ / u) +
        ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, ∫ u in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ =>
          (α n * (ArithmeticFunction.moebius n : ℂ)) *
            ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) u‖ / u :=
        Finset.sum_add_distrib
    _ ≤ C * T ^ (2 + δ) + C * T ^ (2 + δ) := add_le_add h1 h2
    _ = (C + C) * T ^ (2 + δ) := by ring

end

end AegisOmega.TwistDensity
