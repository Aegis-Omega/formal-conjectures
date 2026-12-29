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

import AegisTwistMeanV1
import AegisGqSeriesV1

/-!
# The quadratic twist family from GqAnalytic

A nonnegative cost on *all* positive integers majorizes the bad-prime
indicator after multiplication by T^(gain R * η). The cost can be summed
before choosing any bad zero, parity or character. All twists here use
the actual GqAnalytic definitions on the imprimitive level.
-/

noncomputable section
open Real Complex Filter Topology Nat Finset DirichletCharacter
open scoped NumberTheorySymbols

namespace AegisOmega.TwistBox
open AegisOmega.GqAnalytic AegisOmega.Twist

variable {N M d : ℕ}

/-- Recover a factor of the conductor after multiplying by a character
of coprime conductor. -/
lemma first_cond (χ ψ : DirichletCharacter ℂ N) [NeZero N]
    (hc : χ.conductor.Coprime ψ.conductor) :
    χ.conductor ∣ (χ * ψ).conductor := by
  have h := (conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  rw [mul_inv_cancel_right, conductor_inv] at h
  exact hc.dvd_mul_right.mp h

lemma cond_product (χ ψ : DirichletCharacter ℂ N) [NeZero N]
    (hc : χ.conductor.Coprime ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  apply Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor _ _).trans (Nat.lcm_dvd_mul _ _))
  apply hc.mul_dvd_of_dvd_of_dvd (first_cond _ _ hc)
  rw [mul_comm]
  exact first_cond _ _ hc.symm

variable [NeZero M] [Fact d.Prime]

lemma primitive_twist (ψ : DirichletCharacter ℂ M) (hp : ψ.IsPrimitive)
    (hc : M.Coprime d) (hd : d ≠ 2) : (quadTwist ψ d).IsPrimitive := by
  let leg : DirichletCharacter ℂ d := (chiK d).ringHomComp (algebraMap ℤ ℂ)
  have hn : leg ≠ 1 := by
    intro h
    apply quadTwist_ne_one d hd hc (1 : DirichletCharacter ℂ M)
    unfold quadTwist
    change _ * changeLevel _ leg = 1
    rw [h, map_one, map_one, one_mul]
  have hcond : leg.conductor = d := by
    rcases (Nat.dvd_prime (Fact.out : d.Prime)).mp leg.conductor_dvd_level with hh|hh
    · exact False.elim (hn (eq_one_iff_conductor_eq_one.mpr hh))
    · exact hh
  have hψ : ψ.conductor = M := hp
  change (changeLevel (show M ∣ M * d by simp) ψ *
    changeLevel (show d ∣ M * d by simp) leg).conductor = M * d
  rw [cond_product, conductor_changeLevel, conductor_changeLevel, hψ, hcond]
  rwa [conductor_changeLevel, conductor_changeLevel, hψ, hcond]

lemma legendre_odd (h : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    (chiK d n : ℤ) = J(-d | ordCompl[2] n) := by
  have hd : _root_.Odd d := Nat.odd_iff.mpr (by omega)
  have hm : _root_.Odd (ordCompl[2] n) := coprime_two_left.mp (coprime_ordCompl prime_two hn)
  have ht : J(2 | d) = 1 := by
    rw [jacobiSym.at_two hd, ZMod.χ₈_nat_mod_eight, h]
    rfl
  have hq : J((n:ℤ) | d) = J((ordCompl[2] n : ℕ) | d) := by
    conv_lhs => rw [← ordProj_mul_ordCompl_eq_self n 2]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left, jacobiSym.pow_left,
      ht, one_pow, one_mul]
  change quadraticChar (ZMod d) n = _
  rw [← Int.cast_natCast, ← show legendreSym d n = quadraticChar (ZMod d) ((n:ℤ):ZMod d) from rfl,
    jacobiSym.legendreSym.to_jacobiSym, hq, jacobiSym.quadratic_reciprocity' hm hd]
  simp only [qrSign, ZMod.χ₄_nat_three_mod_four (show d % 4 = 3 by omega),
    ← jacobiSym.mul_left, neg_one_mul]

lemma twist_weight (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M) (n : ℕ+) :
    quadTwist ψ d n = jac (ψ ·) d n := by
  rw [quadTwist_apply, legendre_odd h n.ne_zero]
  rfl

lemma energy_eq (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M)
    (j : Fin 2) (T : ℝ) :
    energy j (quadTwist ψ d ·) T = energy j (jac (ψ ·) d) T := by
  simp only [energy, mass, mob, thetaSeries, gaussianTheta, twist_weight h ψ]

/-- A zero at the original level survives passage to its primitive factor. -/
lemma descend [NeZero N] (ψ : DirichletCharacter ℂ M) (hm : M ∣ N)
    (hc : N.Coprime d) (hd : d ≠ 2) {s : ℂ} (hs : 0 < s.re)
    (hz : entL (quadTwist (ψ.changeLevel hm) d) s = 0) :
    (quadTwist ψ d).LFunction s = 0 := by
  have hn := quadTwist_ne_one d hd (hc.of_dvd_left hm) ψ
  have hl : quadTwist (ψ.changeLevel hm) d =
      changeLevel (Nat.mul_dvd_mul_right hm d) (quadTwist ψ d) := by
    simp [quadTwist, ← changeLevel_trans]
  rw [entL, if_neg (quadTwist_ne_one d hd hc _), hl,
    LFunction_changeLevel _ _ (.inl hn)] at hz
  exact (mul_eq_zero.mp hz).resolve_right (prod_euler_factor_ne_zero _ hs.ne')

lemma twist_neg (h : d % 8 = 7) (ψ : DirichletCharacter ℂ M) :
    quadTwist ψ d (-1) = -ψ (-1) := by
  have hk : chiK d (-1) = -1 := by
    have hL := legendreSym.at_neg_one (show d ≠ 2 by omega)
    rw [ZMod.χ₄_nat_three_mod_four (show d % 4 = 3 by omega)] at hL
    simpa [legendreSym,chiK] using hL
  have he {a b : ℕ} [NeZero b] (hab : a ∣ b) (χ : DirichletCharacter ℂ a) :
      changeLevel hab χ (-1) = χ (-1) := by
    simpa [ZMod.cast_neg_one, (ZMod.natCast_eq_zero_iff b a).mpr hab] using
      changeLevel_eq_cast_of_dvd χ hab (-1)
  rw [quadTwist, MulChar.mul_apply, he, he, MulChar.ringHomComp_apply, hk]
  simp

lemma common_parity (ψ : DirichletCharacter ℂ M) :
    ∃ j : Fin 2, ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 →
      quadTwist ψ d (-1) = (-1)^j.val := by
  rcases ψ.even_or_odd with he|ho
  · refine ⟨1, fun d _ h ↦ ?_⟩
    rw [twist_neg h, he]
    norm_num
  · refine ⟨0, fun d _ h ↦ ?_⟩
    rw [twist_neg h, ho]
    norm_num

variable {R e η : ℝ}

/-- Each character has a single cost function controlling all its zeros at once.
No compactness or finiteness assumption on the set of zeros is needed. -/
theorem one_cost [NeZero N] (ξ : DirichletCharacter ℂ N) (H : ℝ)
    (hR : 2 ≤ R) (he : 0 < e) :
    ∃ (W : ℝ → ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ T d, 0 ≤ W T d) ∧
      (∀ T ≥ (1:ℝ), ∑ d ∈ Ioc 0 ⌊T^2⌋₊, W T d ≤ C * T ^ (2+2*e)) ∧
      ∀ T ≥ (1:ℝ), ∀ d : ℕ, ∀ [Fact d.Prime], d % 8 = 7 → N.Coprime d →
        (N:ℝ) * d ≤ T ^ 2 → ∀ s : ℂ, 2⁻¹ ≤ s.re → |s.im| ≤ H →
        entL (quadTwist ξ d) s = 0 → T ^ (gain R * (s.re - 2⁻¹)) ≤ W T d := by
  obtain ⟨M,hm,ψ,hM,hp,rfl⟩ := exists_isPrimitive_changeLevel_eq ξ
  obtain ⟨j,hj⟩ := common_parity ψ
  obtain ⟨A,hA,ha⟩ := zero_energy j hR
  obtain ⟨B,hB,hb⟩ := energy_mean he
  obtain ⟨c,hc,hg⟩ := exists_pos_le_norm_gaussianMellin (j := j)
    (isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Set.Icc (2⁻¹ : ℝ) 1 ×ℂ Set.Icc (-H) H))
    (fun _ h ↦ lt_of_lt_of_le (by norm_num) (Complex.mem_reProdIm.mp h).1.1)
  let W (T : ℝ) d := (A + energy j (jac (ψ ·) d) T) / c^2
  have hw (T : ℝ) (d : ℕ) : 0 ≤ W T d :=
    div_nonneg (add_nonneg hA (energy_nonneg _ _ _)) (sq_nonneg _)
  refine ⟨W, (A+B) / c^2, by positivity, hw, ?_, ?_⟩
  · intro T hT
    have ht : 0 < T := by linarith
    have hX : (⌊T^2⌋₊ : ℝ) ≤ T ^ (2+2*e) := by
      apply (Nat.floor_le (sq_nonneg T)).trans
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    dsimp only [W]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.card_Ioc, Nat.sub_zero, div_mul_eq_mul_div, add_mul]
    exact div_le_div_of_nonneg_right (add_le_add (by rw [mul_comm A]; gcongr)
      (hb j (ψ ·) (fun n ↦ ψ.norm_le_one _) T ht)) (sq_nonneg _)
  · intro T hT d hp' h8 hn hq s hs ht hz
    have hd : d ≠ 2 := by omega
    have hc' := hn.of_dvd_left hm
    have hne := quadTwist_ne_one d hd hc' ψ
    have hroot := descend ψ hm hn hd (lt_of_lt_of_le (by norm_num) hs) hz
    have hr : s.re < 1 := lt_of_not_ge fun h ↦
      (quadTwist ψ d).LFunction_ne_zero_of_one_le_re (.inl hne) h hroot
    have hmin := hg s ⟨⟨hs,hr.le⟩,abs_le.mp ht⟩
    have hq' : ((M*d:ℕ):ℝ) ≤ T ^ 2 := by
      rw [Nat.cast_mul]
      apply le_trans _ hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) hm)
        (Nat.cast_nonneg _)
    have hdet := ha (by linarith : 0 < T) hq' hne (hj d h8) (primitive_twist ψ hp hc' hd) hs hroot
    rw [energy_eq h8 ψ] at hdet
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hmin 2) (by positivity)).trans hdet

/-- The exception concerns the original character, not merely the principal twist. -/
def Bad (N : ℕ) [NeZero N] (η H : ℝ) (d : ℕ) : Prop :=
  ∃ (_hd : Fact d.Prime), d % 8 = 7 ∧ N.Coprime d ∧ ∃ (ξ : DirichletCharacter ℂ N) (s : ℂ),
    1/2 + η ≤ s.re ∧ |s.im| ≤ H ∧ entL (quadTwist ξ d) s = 0

/-- The right edge can be chosen after the requested saving. -/
lemma choose_edge {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ R : ℝ, 2 ≤ R ∧ 2*u < gain R * η := by
  let R : ℝ := 2 + η / (η-2*u)
  have hd : 0 < η-2*u := by linarith
  have hη : 0 < η := by linarith
  have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R,hR,?_⟩
  rw [gain, div_mul_eq_mul_div, lt_div_iff₀ (by linarith : 0 < R - 2⁻¹)]
  have haux : R * (η-2*u) = 2*(η-2*u) + η := by
    dsimp only [R]; rw [add_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith

open scoped Classical in
theorem scaled_count (N : ℕ) [NeZero N] (H : ℝ) {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T ≥ (1:ℝ), ∀ S : Finset ℕ, S ⊆ Ioc 0 ⌊T^2⌋₊ →
      (∀ d ∈ S, (N:ℝ) * d ≤ T^2 ∧ Bad N η H d) →
      (S.card : ℝ) ≤ D * T ^ (2 * (1-u)) := by
  obtain ⟨R,hR,hgain⟩ := choose_edge hu hh
  let e := (gain R * η - 2*u)/2
  have he : 0 < e := by dsimp [e]; linarith
  choose W C hC hp hb hcharge using fun χ : DirichletCharacter ℂ N ↦ one_cost χ H hR he
  refine ⟨∑ χ, C χ, sum_nonneg (fun χ _ ↦ hC χ), ?_⟩
  intro T hT S hS hx
  have ht : 0 < T := by linarith
  have hlarge (d) (hd : d ∈ S) :
      T ^ (gain R * η) ≤ ∑ χ, W χ T d := by
    obtain ⟨hq,hprime,h8,hcop,ξ,s,hs,hi,hzero⟩ := hx d hd
    apply le_trans _ (single_le_sum (f := fun χ ↦ W χ T d)
      (fun χ _ ↦ hp χ T d) (mem_univ ξ))
    apply le_trans _ (hcharge ξ T hT d h8 hcop hq s (by linarith) hi hzero)
    apply Real.rpow_le_rpow_of_exponent_le hT
    exact mul_le_mul_of_nonneg_left (by linarith) (gain_pos hR).le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (gain R * η))
  rw [mul_assoc, ← Real.rpow_add ht, show 2 * (1 - u) + gain R * η = 2 + 2*e by
    dsimp [e]; ring]
  calc
    _ = ∑ _d ∈ S, T ^ (gain R * η) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ S, ∑ χ, W χ T d := Finset.sum_le_sum hlarge
    _ = ∑ χ, ∑ d ∈ S, W χ T d := sum_comm
    _ ≤ ∑ χ, C χ * T ^ (2+2*e) := by
      refine Finset.sum_le_sum fun χ _ ↦ ?_
      apply le_trans _ (hb χ T hT)
      exact sum_le_sum_of_subset_of_nonneg hS fun d _ _ ↦ hp χ T d
    _ = _ := by rw [Finset.sum_mul]

open scoped Classical in
/-- With any fixed positive loss in the saving, the exponent in X can be
taken as close to 1 − η/2 as desired. This counts all eligible residue
classes together. No Riemann hypothesis or prime number theorem is used. -/
theorem bad_count (N : ℕ) [NeZero N] (H : ℝ) {u : ℝ} (hu : 0 < u) (hh : 2*u < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 0 < X →
    (#{d ∈ Ioc 0 X | Bad N η H d} : ℝ) ≤ C * (X:ℝ) ^ (1-u) := by
  obtain ⟨D,hD,hd⟩ := scaled_count N H hu hh
  refine ⟨D * (N:ℝ) ^ (1-u), by positivity, fun X hX ↦ ?_⟩
  let T : ℝ := √((N:ℝ)*X)
  have hn : 1 ≤ N := NeZero.one_le
  have hsq : T ^ 2 = (N:ℝ) * X := Real.sq_sqrt (by positivity)
  have hT : 1 ≤ T := by
    apply Real.one_le_sqrt.mpr
    exact_mod_cast (Nat.mul_pos (NeZero.pos N) hX : 1 ≤ N * X)
  have hf : ⌊T^2⌋₊ = N*X := by rw [hsq, ← Nat.cast_mul, floor_natCast]
  have hpow : (N:ℝ) ^ (1-u) * (X:ℝ) ^ (1-u) = T ^ (2 * (1-u)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity), ← hsq, ← Real.rpow_natCast_mul
      (show 0 ≤ T by linarith)]
    norm_num
  rw [mul_assoc, hpow]
  apply hd T hT
  · intro d h
    obtain ⟨hd,_⟩ := mem_filter.mp h
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hd
    rw [hf]
    exact mem_Ioc.mpr ⟨hp,hl.trans (Nat.le_mul_of_pos_left _ hn)⟩
  · intro d h
    obtain ⟨hd,hb⟩ := mem_filter.mp h
    refine ⟨?_,hb⟩
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hd).2) (by positivity)

#print axioms one_cost
#print axioms bad_count

end AegisOmega.TwistBox
end
