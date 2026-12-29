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

import FormalConjecturesUtil.AegisQ20.AegisPolyaVinogradovV1

/-!
# The Jacobi correlation on a full interval

This is a standalone integer proof. A bad denominator is detected by
one odd exponent in its prime factorization. We use the ordinary
Chinese remainder theorem to force the value -1 on this factor.
The analytic input is TWIST-01, including imprimitive characters.
-/

noncomputable section
open Nat Finset Real Complex
open scoped NumberTheorySymbols
namespace AegisOmega.TwistBox
open AegisOmega.Twist

variable {b : ℕ}

lemma Jcongr {x y : ℤ} (h : (x : ZMod b) = (y : ZMod b)) :
    J(x | b) = J(y | b) := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' x y b).mp h)

/-- Every nonsquare has a prime factor occurring with odd exponent. -/
lemma odd_place (h : ¬IsSquare b) :
    ∃ p ∈ b.primeFactors, Odd (b.factorization p) := by
  by_contra! hbad
  apply h
  have hb : b ≠ 0 := fun e ↦ h (e.symm ▸ (show IsSquare (0 : ℕ) from ⟨0, by simp⟩))
  rw [prod_primeFactors_coe_pow_factorization hb]
  apply Finset.isSquare_prod
  intro p _
  obtain ⟨a, ha⟩ : Even (b.factorization p.val) :=
    Nat.not_odd_iff_even.mp (hbad _ p.property)
  exact ⟨p.val ^ a, by rw [ha, pow_add]⟩

lemma jacobi_witness (hb : Odd b) (h : ¬ IsSquare b) :
    ∃ x : ℕ, J(x | b) = -1 := by
  obtain ⟨p,hpb,ho⟩ := odd_place h
  have hp := prime_of_mem_primeFactors hpb
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := hb.ne_two_of_dvd_nat (dvd_of_mem_primeFactors hpb)
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder (coprime_ordCompl hp hb.pos.ne') a.val 1
  have hneg : J(x | p) = -1 := by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hx, ZMod.natCast_zmod_val]
    exact ha
  have hone : J(x | ordCompl[p] b) = 1 := by
    apply (Jcongr (x := x) (y := 1) _).trans (jacobiSym.one_left _)
    simp only [Int.cast_natCast, Int.cast_one]
    rw [← Nat.cast_one (R := ZMod (ordCompl[p] b))]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hy
  have hu : ordCompl[p] b ≠ 0 := (Nat.ordCompl_pos p hb.pos.ne').ne'
  refine ⟨x, ?_⟩
  calc
    J(x | b) = J(x | p ^ b.factorization p * ordCompl[p] b) := by
      rw [ordProj_mul_ordCompl_eq_self]
    _ = _ := by rw [jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) hu,
      jacobiSym.pow_right, hneg, ho.neg_one_pow, hone, mul_one]

/-- Cast the values, not the index. Works also for induced characters. -/
def symbol (b : ℕ) [NeZero b] : DirichletCharacter ℂ b where
  toFun z := J(z.val | b)
  map_one' := by
    have h : J((1 : ZMod b).val | b) = J(1 | b) :=
      Jcongr (by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one])
    rw [h, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    have h : J((x*y).val | b) = J((x.val:ℤ) * y.val | b) :=
      Jcongr (by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul])
    rw [h, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' x hx := by
    have h : ¬ x.val.Coprime b := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact hx
    have hz : J(x.val | b) = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr
      (by rw [Int.gcd_natCast_natCast]; exact h)
    rw [hz, Int.cast_zero]

lemma symbol_cast [NeZero b] (x : ℤ) : symbol b x = J(x | b) := by
  change (J((x : ZMod b).val | b) : ℂ) = _
  rw [Jcongr (y := x) (by simp only [Int.cast_natCast,ZMod.natCast_zmod_val])]

lemma symbol_ne_one [NeZero b] (hb : Odd b) (h : ¬ IsSquare b) : symbol b ≠ 1 := by
  obtain ⟨x,hx⟩ := jacobi_witness hb h
  have hv := symbol_cast (b := b) x
  rw [hx, Int.cast_neg, Int.cast_one] at hv
  intro he
  rw [he] at hv
  by_cases hu : IsUnit (((x:ℤ) : ZMod b))
  · rw [MulChar.one_apply hu] at hv; norm_num at hv
  · rw [MulChar.map_nonunit _ hu] at hv; norm_num at hv

lemma symbol_bound (x : ℤ) (b : ℕ) : ‖(J(x | b) : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy x b with h|h|h <;> simp [h]

lemma odd_sum (hb : Odd b) (h : ¬ IsSquare b) (X : ℕ) :
    ‖∑ d ∈ Ioc 0 X, (J(-d | b) : ℂ)‖ ≤ 2 * √b * (1 + Real.log b) := by
  let : NeZero b := ⟨hb.pos.ne'⟩
  have he (d : ℕ) : (J(-d | b) : ℂ) = symbol b (-1) * symbol b d := by
    rw [← symbol_cast, ← map_mul]
    simp
  simp_rw [he, ← Finset.mul_sum, norm_mul]
  apply le_trans _ (polya_vinogradov (symbol_ne_one hb h) X)
  exact mul_le_of_le_one_left (norm_nonneg _) ((symbol b).norm_le_one (-1))


/-- Square extraction after removing an arbitrary common multiplier. -/
lemma coprime_part_square {u v g : ℕ} (hu : u * g ≠ 0) (hv : v * g ≠ 0)
    (hc : u.Coprime v) (hs : IsSquare (u * g * (v * g))) : IsSquare u := by
  by_contra h
  obtain ⟨p,hp,ho⟩ := odd_place h
  have hvp : ¬p ∣ v := (prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
    (hc.of_dvd_left (dvd_of_mem_primeFactors hp))
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp hs
  have he := congrArg (fun a : ℕ ↦ a.factorization p) hw
  rw [Nat.factorization_mul hu hv, Nat.factorization_mul (left_ne_zero_of_mul hu)
    (right_ne_zero_of_mul hu), Nat.factorization_mul (left_ne_zero_of_mul hv)
      (right_ne_zero_of_mul hv), Nat.factorization_pow] at he
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hvp] at he
  rw [odd_iff] at ho
  omega

/-- The collision parameters are exactly two independent powers of two,
a common odd divisor, and two square parts. -/
lemma diagonal_form {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hs : IsSquare (ordCompl[2] (n*m))) :
    ∃ i k a b c : ℕ, n = 2^i * (b^2 * a) ∧ m = 2^k * (c^2 * a) := by
  have hu := ordCompl_pos 2 hn
  have hv := ordCompl_pos 2 hm
  obtain ⟨a,u,v,_,hc,he,hf⟩ := Nat.exists_coprime'
    (Nat.gcd_pos_of_pos_left (ordCompl[2] m) hu)
  rw [ordCompl_mul,he,hf] at hs
  rw [he] at hu
  rw [hf] at hv
  obtain ⟨b,rfl⟩ := (isSquare_iff_exists_sq u).mp (coprime_part_square hu.ne' hv.ne' hc hs)
  obtain ⟨c,rfl⟩ := (isSquare_iff_exists_sq v).mp
    (coprime_part_square hv.ne' hu.ne' hc.symm (by rw [mul_comm]; exact hs))
  refine ⟨n.factorization 2, m.factorization 2, a, b, c, ?_, ?_⟩
  · rw [← he, ordProj_mul_ordCompl_eq_self]
  · rw [← hf, ordProj_mul_ordCompl_eq_self]

/-- Pair majorant measured on its parameters. The two geometric sums
are separate, so no exceptional multiplier at 2 is needed. -/
theorem diagonal_majorant {a : ℝ} (ha : 1 / 2 < a) :
    ∃ D : ℕ+ × ℕ+ → ℝ, Summable D ∧ (∀ p, 0 ≤ D p) ∧
      ∀ m n : ℕ+, IsSquare (ordCompl[2] (m * n : ℕ)) →
        (m * n : ℝ) ^ (-a) ≤ D (m,n) := by
  let z : ℕ → ℝ := fun n ↦ (n:ℝ) ^ (2 * -a)
  let r := (2:ℝ) ^ (-a)
  have hz : Summable (fun n ↦ ‖z n‖) :=
    (summable_nat_rpow.mpr (by linarith : 2 * -a < -1)).norm
  have hr : Summable (fun i : ℕ ↦ ‖r ^ i‖) :=
    (summable_geometric_of_lt_one (by dsimp [r]; positivity : 0 ≤ r)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).norm
  let f (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) :=
    (r ^ x.1.1 * r ^ x.1.2) * (z x.2.1 * (z x.2.2.1 * z x.2.2.2))
  let ind (x : (ℕ × ℕ) × ℕ × ℕ × ℕ) :=
    ((2 ^ x.1.1 * (x.2.2.1 ^ 2 * x.2.1)).toPNat',
      (2 ^ x.1.2 * (x.2.2.2 ^ 2 * x.2.1)).toPNat')
  have hf : Summable f :=
    summable_mul_of_summable_norm (hr.mul_norm hr) (hz.mul_norm (hz.mul_norm hz))
  have hfn : ∀ x, 0 ≤ f x := by intro x; dsimp [f,z,r]; positivity
  refine ⟨_, (hf.hasSum.tsum_fiberwise ind).summable, fun p ↦ tsum_nonneg (fun _ ↦ hfn _), ?_⟩
  intro m n hs
  obtain ⟨i,k,b,u,v,he,hf'⟩ := diagonal_form m.ne_zero n.ne_zero hs
  have hind : ind ((i,k),b,u,v) = (m,n) := by simp [ind, ← he, ← hf']
  have hw (d : ℕ) : ((2:ℝ) ^ d) ^ (-a) = r ^ d := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  have hsq (d : ℕ) : ((d:ℝ) ^ 2) ^ (-a) = z d := by
    rw [← Real.rpow_natCast_mul (by positivity)]
    simp [z]
  have hval : (m * n : ℝ) ^ (-a) = f ((i,k),b,u,v) := by
    rw [he,hf']
    push_cast
    have eq : 2 ^ i * ((u:ℝ) ^ 2 * b) * (2 ^ k * ((v:ℝ) ^ 2 * b)) =
        (2 ^ i * (2:ℝ) ^ k) * (b ^ 2 * (u ^ 2 * (v:ℝ) ^ 2)) := by ring
    rw [eq]
    dsimp only [f]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), hw, hw, Real.mul_rpow (by positivity) (by positivity), hsq,
      Real.mul_rpow (by positivity) (by positivity), hsq, hsq]
  rw [hval]
  exact (hf.subtype _).le_tsum ⟨((i,k),b,u,v), hind⟩ (fun _ _ ↦ hfn _)

/-- Outside the collision set a tiny power absorbs the PV logarithm. -/
lemma offdiag_power {a : ℝ} (ha : 0 < a) (hn : b ≠ 0)
    (h : ¬IsSquare (ordCompl[2] b)) (X : ℕ) :
    ‖∑ d ∈ Ioc 0 X, (J(-d | ordCompl[2] b) : ℂ)‖ ≤
      2 * (1 + a⁻¹) * (b : ℝ) ^ (1/2 + a) := by
  have hu : Odd (ordCompl[2] b) := Nat.coprime_two_left.mp (coprime_ordCompl prime_two hn)
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h₂ : 1 + Real.log b ≤ (1 + a⁻¹) * (b:ℝ) ^ a := by
    rw [add_mul, one_mul, inv_mul_eq_div]
    exact add_le_add (Real.one_le_rpow h₁ ha.le) (Real.log_le_rpow_div (by positivity) ha)
  have hb : 1 ≤ ((ordCompl[2] b : ℕ) : ℝ) := by exact_mod_cast hu.pos
  have hp := Nat.ordCompl_le b 2
  calc
    _ ≤ 2 * √(ordCompl[2] b : ℕ) * (1 + Real.log (ordCompl[2] b : ℕ)) := odd_sum hu h X
    _ ≤ 2 * √b * (1 + Real.log b) := by
      have : 0 ≤ Real.log b := Real.log_nonneg h₁
      have hlog : 0 ≤ Real.log (ordCompl[2] b : ℕ) := Real.log_nonneg hb
      have hble : ((ordCompl[2] b : ℕ) : ℝ) ≤ b := by exact_mod_cast hp
      gcongr
    _ ≤ 2 * √b * ((1 + a⁻¹) * (b:ℝ) ^ a) := by gcongr
    _ = _ := by rw [Real.rpow_add (by linarith : 0 < (b : ℝ)), Real.sqrt_eq_rpow]; ring

#print axioms jacobi_witness
#print axioms diagonal_majorant
#print axioms offdiag_power

end AegisOmega.TwistBox
end
