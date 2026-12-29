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
import AegisMeshZLV1
import AegisTwistJacobiMeanV1

/-!
# AEGIS Ω TWIST-05: a good prime, and `TwistSelection`

Fix `1/2 < β` and `H`. A prime `d ≡ 9239 (mod 18480)` is *bad* for a character `ξ` modulo
`18480` if `L(s, ξ · (·/d))` (the ZL `entL ∘ quadTwist`) vanishes at some `z` with `β ≤ re z`
and `|im z| ≤ H` (`badSet`).

* `isPrimitive_quadTwist`: for `ψ` primitive modulo `f` and `d ∤ f` an odd prime, `ψ · (·/d)` is
  primitive modulo `f d` (conductors: `f ∣ lcm(c, d)` and `d ∣ lcm(c, f)`).
* `LFunction_eq_zero_of_entL`: a zero of `L(s, ξ · (·/d))` in `re s > 0` is a zero of
  `L(s, ψ · (·/d))` for the primitive `ψ` inducing `ξ` (Euler factors, TWIST-01).
* `jacobiSym_nat_prime_eq`: for `d ≡ 7 (mod 8)` and `n ≠ 0`, `(n/d) = (-d/n°)`
  (quadratic reciprocity), so `ψ · (·/d)` has the coefficients `ψ(n) (-d/n°)` of TWIST-04.
* `card_badSet_le`: by zero detection (TWIST-03) and the mean value (TWIST-04), at most
  `C X ^ (1 - δ/2)` bad primes are `≤ X`.
* `summable_of_card_le`: such a sparse set has `∑ d ^ (-σ) < ∞` for `σ > 1 - δ/2`.
* `exists_good_prime`: Dirichlet's divergence `∑_{p ≡ 9239} log p / p = ∞` (Mathlib) leaves a
  prime that is bad for no `ξ`.
* `twistSelection : TwistSelection`, and `rh_of_sampleInput`.

The plan is the one of grh-lean's `QuadraticTwist` (Alpöge et al.; Jutila 1975,
Heath-Brown 1995); the statements and proofs here are written for AEGIS, on the TWIST-01/02
modules of PR #92 and the ZL definitions, and use no grh-lean constant.
-/

namespace AegisOmega.TwistSelect

open Complex DirichletCharacter Filter Topology
open AegisOmega.GqAnalytic AegisOmega.TwistDensity AegisOmega.Twist
open scoped NumberTheorySymbols

noncomputable section

/-! ### Reciprocity -/

lemma chiK_apply_nat (d : ℕ) [Fact d.Prime] (n : ℕ) :
    (chiK d (n : ZMod d) : ℤ) = jacobiSym n d := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp [chiK, legendreSym]

/-- For a prime `d ≡ 7 (mod 8)` and `n ≠ 0`: `(n/d) = (-d/n°)`. -/
lemma jacobiSym_nat_prime_eq {d : ℕ} (h8 : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    jacobiSym (n : ℤ) d = jacobiSym (-(d : ℤ)) (ordCompl[2] n) := by
  have hdodd : _root_.Odd d := Nat.odd_iff.2 (by omega)
  have hmodd : _root_.Odd (ordCompl[2] n) := odd_ordCompl_two hn
  have hsplit : (n : ℤ) = 2 ^ (n.factorization 2) * ((ordCompl[2] n : ℕ) : ℤ) := by
    have := Nat.ordProj_mul_ordCompl_eq_self n 2
    exact_mod_cast this.symm
  have h2 : jacobiSym 2 d = 1 := by
    rw [jacobiSym.at_two hdodd, ZMod.χ₈_nat_mod_eight, h8]
    rfl
  have h4 : ZMod.χ₄ (d : ZMod 4) = -1 := ZMod.χ₄_nat_three_mod_four (by omega)
  rw [hsplit, jacobiSym.mul_left, jacobiSym.pow_left, h2, one_pow, one_mul,
    jacobiSym.quadratic_reciprocity' hmodd hdodd, qrSign, h4,
    show (-(d : ℤ)) = -1 * (d : ℤ) by ring, jacobiSym.mul_left]

/-! ### The twist of a primitive character -/

lemma chiC_ne_one (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) :
    (chiK d).ringHomComp (algebraMap ℤ ℂ) ≠ 1 := by
  intro h
  have hch : ringChar (ZMod d) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hch
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
  have hu : IsUnit b := isUnit_iff_ne_zero.2 hb0
  have h1 := congrArg (fun χ : DirichletCharacter ℂ d => χ b) h
  simp only [MulChar.ringHomComp_apply, MulChar.one_apply hu] at h1
  simp only [chiK, hb] at h1
  norm_num at h1

/-- For `ψ` primitive modulo `f` and an odd prime `d ∤ f`, `ψ · (·/d)` is primitive. -/
lemma isPrimitive_quadTwist {f : ℕ} [NeZero f] {ψ : DirichletCharacter ℂ f} (hψ : ψ.IsPrimitive)
    (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) (hcop : f.Coprime d) : (quadTwist ψ d).IsPrimitive := by
  have hd : d.Prime := Fact.out
  have : NeZero d := ⟨hd.ne_zero⟩
  set χ₁ : DirichletCharacter ℂ (f * d) := ψ.changeLevel ⟨d, rfl⟩ with hχ₁
  set χ₂ : DirichletCharacter ℂ (f * d) :=
    changeLevel (by simp) ((chiK d).ringHomComp (algebraMap ℤ ℂ)) with hχ₂
  have hq : quadTwist ψ d = χ₁ * χ₂ := rfl
  have h1 : χ₁.conductor = f := by
    rw [hχ₁, conductor_changeLevel, (isPrimitive_def ψ).1 hψ]
  have h2 : χ₂.conductor = d := by
    rw [hχ₂, conductor_changeLevel]
    rcases (Nat.dvd_prime hd).1 (conductor_dvd_level ((chiK d).ringHomComp (algebraMap ℤ ℂ)))
      with h | h
    · exact absurd (eq_one_iff_conductor_eq_one.2 h) (chiC_ne_one d hd2)
    · exact h
  rw [isPrimitive_def, hq]
  have hf : f ∣ (χ₁ * χ₂).conductor := by
    have e : χ₁ * χ₂ * χ₂⁻¹ = χ₁ := mul_inv_cancel_right χ₁ χ₂
    have h := conductor_mul_dvd_lcm_conductor (χ₁ * χ₂) χ₂⁻¹
    rw [e, h1, conductor_inv, h2] at h
    exact hcop.dvd_of_dvd_mul_right (h.trans (Nat.lcm_dvd_mul _ d))
  have hdc : d ∣ (χ₁ * χ₂).conductor := by
    have e : χ₁⁻¹ * (χ₁ * χ₂) = χ₂ := inv_mul_cancel_left χ₁ χ₂
    have h := conductor_mul_dvd_lcm_conductor χ₁⁻¹ (χ₁ * χ₂)
    rw [e, h2, conductor_inv, h1] at h
    exact hcop.symm.dvd_of_dvd_mul_left (h.trans (Nat.lcm_dvd_mul f _))
  exact Nat.dvd_antisymm (conductor_dvd_level _) (hcop.mul_dvd_of_dvd_of_dvd hf hdc)

lemma changeLevel_quadTwist {f q : ℕ} (hfq : f ∣ q) (ψ : DirichletCharacter ℂ f) (d : ℕ)
    [Fact d.Prime] :
    changeLevel (Nat.mul_dvd_mul_right hfq d) (quadTwist ψ d) = quadTwist (changeLevel hfq ψ) d := by
  unfold quadTwist
  simp only [map_mul, ← changeLevel_trans]

/-- A zero of `L(s, ξ · (·/d))` in `re s > 0` is a zero of `L(s, ψ · (·/d))`, for `ψ`
inducing `ξ`. -/
lemma LFunction_eq_zero_of_entL {f : ℕ} [NeZero f] (hf : f ∣ 18480) (ψ : DirichletCharacter ℂ f)
    (d : ℕ) [Fact d.Prime] (hd2 : d ≠ 2) (hcop : Nat.Coprime 18480 d) {z : ℂ} (hz : 0 < z.re)
    (h : entL (quadTwist (changeLevel hf ψ) d) z = 0) : LFunction (quadTwist ψ d) z = 0 := by
  have hne : quadTwist (changeLevel hf ψ) d ≠ 1 := quadTwist_ne_one d hd2 hcop _
  have hfc : f.Coprime d := Nat.Coprime.coprime_dvd_left hf hcop
  have hne' : quadTwist ψ d ≠ 1 := quadTwist_ne_one d hd2 hfc ψ
  unfold entL at h
  rw [if_neg hne, ← changeLevel_quadTwist hf, LFunction_changeLevel _ _ (.inl hne')] at h
  exact (mul_eq_zero.1 h).resolve_right (prod_euler_factor_ne_zero _ hz.ne')

/-! ### The tail masses of the twisted family -/

lemma tailMass_congr {j : Fin 2} {c c' : ℕ → ℂ} (h : ∀ n, n ≠ 0 → c n = c' n) (T : ℝ) :
    tailMass j c T = tailMass j c' T := by
  have hθ : ∀ b b' : ℕ → ℂ, (∀ n, n ≠ 0 → b n = b' n) → thetaSeries j b = thetaSeries j b' := by
    intro b b' hb
    funext u
    rw [thetaSeries_apply, thetaSeries_apply, gaussianTheta_apply, gaussianTheta_apply]
    congr 1
    exact tsum_congr fun n => by rw [hb n n.ne_zero]
  unfold tailMass
  rw [hθ c c' h, hθ (fun n => c n * (ArithmeticFunction.moebius n : ℂ))
    (fun n => c' n * (ArithmeticFunction.moebius n : ℂ)) fun n hn => by rw [h n hn]]

/-- The coefficients of `ψ · (·/d)` are `ψ(n) (-d/n°)` for `n ≠ 0`. -/
lemma quadTwist_apply_eq {f : ℕ} [NeZero f] (ψ : DirichletCharacter ℂ f) (d : ℕ) [Fact d.Prime]
    (h8 : d % 8 = 7) {n : ℕ} (hn : n ≠ 0) :
    quadTwist ψ d n = ψ n * ((jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℤ) : ℂ) := by
  rw [quadTwist_apply, chiK_apply_nat, jacobiSym_nat_prime_eq h8 hn]

/-- Zero detection for both parities at once. -/
lemma mass_lt_of_zero' {δ : ℝ} (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → (q : ℝ) ≤ T ^ 2 → 1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H →
        χ.LFunction s = 0 →
          T ^ (2 * δ) < tailMass 0 (fun n : ℕ => χ n) T + tailMass 1 (fun n : ℕ => χ n) T := by
  filter_upwards [mass_lt_of_zero 0 hδ H, mass_lt_of_zero 1 hδ H, eventually_gt_atTop 0]
    with T h0 h1 hT q _ χ s hprim hne hq hs hH hL
  rcases χ.even_or_odd with he | ho
  · have := h0 hprim hne (by rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_zero]; exact he)
      hq hs hH hL
    linarith [tailMass_nonneg (j := 1) (c := fun n : ℕ => χ n) hT]
  · have := h1 hprim hne (by rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one]; exact ho)
      hq hs hH hL
    linarith [tailMass_nonneg (j := 0) (c := fun n : ℕ => χ n) hT]

/-! ### Bad primes are rare -/

/-- The primes `d ≡ 9239 (mod 18480)` for which `L(s, ξ · (·/d))` vanishes somewhere in
`β ≤ re`, `|im| ≤ H`. -/
def badSet (ξ : DirichletCharacter ℂ 18480) (β H : ℝ) : Set ℕ :=
  {d | ∃ hd : d.Prime, (d : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) ∧ ∃ z : ℂ, β ≤ z.re ∧
    |z.im| ≤ H ∧ haveI : Fact d.Prime := ⟨hd⟩; entL (quadTwist ξ d) z = 0}

lemma mod_facts {d : ℕ} (h : (d : ZMod 18480) = ((9239 : ℕ) : ZMod 18480)) :
    d % 8 = 7 ∧ Nat.Coprime 18480 d ∧ d ≠ 2 := by
  have h' : d % 18480 = 9239 := by
    have := (ZMod.natCast_eq_natCast_iff' d 9239 18480).1 h
    simpa using this
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.Coprime, Nat.gcd_rec, h']
  norm_num

open Classical in
/-- At most `C X ^ (1 - δ/2)` primes `≤ X` are bad for `ξ`. -/
lemma card_badSet_le (ξ : DirichletCharacter ℂ 18480) {δ : ℝ} (hδ : 0 < δ) (H : ℝ) :
    ∃ C X₀ : ℝ, ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc 0 X).filter (· ∈ badSet ξ (1 / 2 + 9 * δ) H)).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - δ / 2) := by
  classical
  obtain ⟨f, hf, ψ, hfz, hprim, rfl⟩ := exists_isPrimitive_changeLevel_eq ξ
  obtain ⟨C₀, hC₀⟩ := sum_tailMass_le 0 hδ
  obtain ⟨C₁, hC₁⟩ := sum_tailMass_le 1 hδ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (mass_lt_of_zero' hδ H)
  refine ⟨(C₀ + C₁) * (18480 : ℝ) ^ (1 - δ / 2), (max T₀ 1) ^ 2, fun X hX => ?_⟩
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  set T : ℝ := √(18480 * (X : ℝ)) with hTdef
  have hT2 : T ^ 2 = 18480 * X := Real.sq_sqrt (by positivity)
  have hTge : max T₀ 1 ≤ T := by
    rw [hTdef]
    apply Real.le_sqrt_of_sq_le
    have h1 : (0 : ℝ) ≤ (max T₀ 1) ^ 2 := sq_nonneg _
    linarith
  have hT : 0 < T := by linarith [le_max_right T₀ 1]
  set F := (Finset.Ioc 0 X).filter (· ∈ badSet (changeLevel hf ψ) (1 / 2 + 9 * δ) H) with hF
  have hbad : ∀ d ∈ F, T ^ (2 * δ) <
      tailMass 0 (fun n : ℕ => ψ n * ((jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T +
        tailMass 1 (fun n : ℕ => ψ n * ((jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T := by
    intro d hdF
    rw [hF, Finset.mem_filter, Finset.mem_Ioc] at hdF
    obtain ⟨⟨_, hdX⟩, hd, hmod, z, hz1, hz2, hz⟩ := hdF
    obtain ⟨h8, hcop, hd2⟩ := mod_facts hmod
    have : Fact d.Prime := ⟨hd⟩
    have : NeZero f := hfz
    have hfc : f.Coprime d := Nat.Coprime.coprime_dvd_left hf hcop
    have hzre : 0 < z.re := by linarith
    have hL := LFunction_eq_zero_of_entL hf ψ d hd2 hcop hzre hz
    have hq : ((f * d : ℕ) : ℝ) ≤ T ^ 2 := by
      rw [hT2]
      have hf' : (f : ℝ) ≤ 18480 := by exact_mod_cast Nat.le_of_dvd (by norm_num) hf
      have hdX' : (d : ℝ) ≤ X := by exact_mod_cast hdX
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) f, Nat.cast_nonneg (α := ℝ) d]
    have key := hT₀ T ((le_max_left _ _).trans hTge) (isPrimitive_quadTwist hprim d hd2 hfc)
      (quadTwist_ne_one d hd2 hfc ψ) hq hz1 hz2 hL
    rw [tailMass_congr (fun n hn => quadTwist_apply_eq ψ d h8 hn),
      tailMass_congr (fun n hn => quadTwist_apply_eq ψ d h8 hn)] at key
    exact key
  have hsub : F ⊆ Finset.Ioc 0 ⌊T ^ 2⌋₊ := by
    intro d hd
    rw [hF, Finset.mem_filter, Finset.mem_Ioc] at hd
    rw [Finset.mem_Ioc]
    refine ⟨hd.1.1, Nat.le_floor ?_⟩
    rw [hT2]
    have : (d : ℝ) ≤ X := by exact_mod_cast hd.1.2
    linarith
  have hg0 : ∀ v : ℕ, 0 ≤
      tailMass 0 (fun n : ℕ => ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T +
        tailMass 1 (fun n : ℕ => ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T :=
    fun v => add_nonneg (tailMass_nonneg hT) (tailMass_nonneg hT)
  have h0 := hC₀ T hT (fun n => ψ n) (fun n => DirichletCharacter.norm_le_one ψ n)
  have h1 := hC₁ T hT (fun n => ψ n) (fun n => DirichletCharacter.norm_le_one ψ n)
  have hcard : (F.card : ℝ) * T ^ (2 * δ) ≤ (C₀ + C₁) * T ^ (2 + δ) := by
    calc (F.card : ℝ) * T ^ (2 * δ) = ∑ d ∈ F, T ^ (2 * δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ F, (tailMass 0 (fun n : ℕ =>
            ψ n * ((jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T +
          tailMass 1 (fun n : ℕ => ψ n * ((jacobiSym (-(d : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T) :=
          Finset.sum_le_sum fun d hd => (hbad d hd).le
      _ ≤ ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, (tailMass 0 (fun n : ℕ =>
            ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T +
          tailMass 1 (fun n : ℕ => ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hg0 v
      _ = (∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, tailMass 0 (fun n : ℕ =>
            ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T) +
          ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, tailMass 1 (fun n : ℕ =>
            ψ n * ((jacobiSym (-(v : ℤ)) (ordCompl[2] n) : ℤ) : ℂ)) T := Finset.sum_add_distrib
      _ ≤ (C₀ + C₁) * T ^ (2 + δ) := by linarith
  have hTδ : 0 < T ^ (2 * δ) := Real.rpow_pos_of_pos hT _
  have hfinal : (F.card : ℝ) ≤ (C₀ + C₁) * T ^ (2 - δ) := by
    have e : T ^ (2 + δ) = T ^ (2 - δ) * T ^ (2 * δ) := by
      rw [← Real.rpow_add hT]
      congr 1
      ring
    rw [e, ← mul_assoc] at hcard
    exact le_of_mul_le_mul_right hcard hTδ
  have hpow : T ^ (2 - δ) = (18480 : ℝ) ^ (1 - δ / 2) * (X : ℝ) ^ (1 - δ / 2) := by
    rw [← Real.mul_rpow (by norm_num) hX0, ← hT2, ← Real.rpow_natCast, ← Real.rpow_mul hT.le]
    congr 1
    push_cast
    ring
  rw [hpow] at hfinal
  calc (F.card : ℝ) ≤ (C₀ + C₁) * ((18480 : ℝ) ^ (1 - δ / 2) * (X : ℝ) ^ (1 - δ / 2)) := hfinal
    _ = (C₀ + C₁) * (18480 : ℝ) ^ (1 - δ / 2) * (X : ℝ) ^ (1 - δ / 2) := by ring

open Classical in
/-- A set with at most `C X ^ (1 - ε)` elements `≤ X` has `∑ d ^ (-σ) < ∞` for `σ > 1 - ε`. -/
lemma summable_of_card_le {S : Set ℕ} {C X₀ ε σ : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hσ : 1 - ε < σ)
    (h : ∀ X : ℕ, X₀ ≤ X → (((Finset.Ioc 0 X).filter (· ∈ S)).card : ℝ) ≤ C * (X : ℝ) ^ (1 - ε)) :
    Summable (S.indicator fun d : ℕ => (d : ℝ) ^ (-σ)) := by
  classical
  set r : ℕ → ℕ := fun d => ((Finset.Ioc 0 d).filter (· ∈ S)).card with hr
  have hε' : 0 < 1 - ε := by linarith
  set p : ℝ := σ / (1 - ε) with hp
  have hp1 : 1 < p := by
    rw [hp, lt_div_iff₀ hε']
    linarith
  have hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → r x < r y := by
    intro x _ y hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨y, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, le_rfl⟩, hy⟩
      · rw [Finset.mem_filter, Finset.mem_Ioc]
        omega
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_Ioc] at ht ⊢
      exact ⟨⟨ht.1.1, ht.1.2.trans hxy.le⟩, ht.2⟩
  have hinj : Function.Injective fun x : S => r x := by
    intro x y hxy
    by_contra hne
    have hne' : (x : ℕ) ≠ y := fun h => hne (Subtype.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · exact (hmono x x.2 y y.2 hlt).ne hxy
    · exact (hmono y y.2 x x.2 hlt).ne hxy.symm
  have hS : Summable (S.indicator fun d : ℕ => C ^ p * ((r d : ℕ) : ℝ) ^ (-p)) := by
    rw [← summable_subtype_iff_indicator]
    have := (Real.summable_nat_rpow.2 (by linarith : -p < -1)).comp_injective hinj
    exact this.mul_left (C ^ p)
  refine Summable.of_norm_bounded_eventually hS ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (max 1 ⌈X₀⌉₊)] with d hd
  by_cases hdS : d ∈ S
  · rw [Set.indicator_of_mem hdS, Set.indicator_of_mem hdS]
    have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
    have hdX : X₀ ≤ d := (Nat.le_ceil X₀).trans (by exact_mod_cast (le_max_right _ _).trans hd)
    have hrd : 1 ≤ r d := Finset.card_pos.2 ⟨d, by
      rw [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hd1, le_rfl⟩, hdS⟩⟩
    have hbound := h d hdX
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hrpos : (0 : ℝ) < r d := by exact_mod_cast hrd
    have hrd' : (1 : ℝ) ≤ r d := by exact_mod_cast hrd
    have hdε : 0 < (d : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hdpos _
    have hC : 0 < C := by
      by_contra hC
      push Not at hC
      have : C * (d : ℝ) ^ (1 - ε) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hdε.le
      have hb : (r d : ℝ) ≤ C * (d : ℝ) ^ (1 - ε) := hbound
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hdpos.le _)]
    have h1 : (r d : ℝ) / C ≤ (d : ℝ) ^ (1 - ε) := by
      rw [div_le_iff₀ hC]
      have hb : (r d : ℝ) ≤ C * (d : ℝ) ^ (1 - ε) := hbound
      linarith
    have h2 : ((r d : ℝ) / C) ^ p ≤ ((d : ℝ) ^ (1 - ε)) ^ p :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    have hσp : (1 - ε) * p = σ := by
      rw [hp]
      field_simp
    rw [← Real.rpow_mul hdpos.le, hσp] at h2
    calc (d : ℝ) ^ (-σ) = ((d : ℝ) ^ σ)⁻¹ := Real.rpow_neg hdpos.le σ
      _ ≤ (((r d : ℝ) / C) ^ p)⁻¹ := inv_anti₀ (by positivity) h2
      _ = C ^ p * ((r d : ℕ) : ℝ) ^ (-p) := by
          rw [Real.div_rpow hrpos.le hC.le, Real.rpow_neg hrpos.le, inv_div, div_eq_mul_inv]
  · rw [Set.indicator_of_notMem hdS, Set.indicator_of_notMem hdS, norm_zero]

/-! ### A good prime -/

/-- **A good prime.** For `1/2 < β` and any `H` some prime `d ≡ 9239 (mod 18480)` has
`L(s, ξ · (·/d)) ≠ 0` for every character `ξ` modulo `18480` and every `s` with `β ≤ re s` and
`|im s| ≤ H`. -/
theorem exists_good_prime {β : ℝ} (hβ : 1 / 2 < β) (H : ℝ) :
    ∃ d : ℕ, ∃ hd : d.Prime, (d : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) ∧
      ∀ (ξ : DirichletCharacter ℂ 18480) (z : ℂ), β ≤ z.re → |z.im| ≤ H →
        haveI : Fact d.Prime := ⟨hd⟩; entL (quadTwist ξ d) z ≠ 0 := by
  classical
  set δ : ℝ := min ((β - 1 / 2) / 9) (1 / 10) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 10 := min_le_right _ _
  have hβ' : 1 / 2 + 9 * δ ≤ β := by
    have := min_le_left ((β - 1 / 2) / 9) (1 / 10)
    linarith
  have hS : ∀ ξ : DirichletCharacter ℂ 18480,
      Summable ((badSet ξ (1 / 2 + 9 * δ) H).indicator fun d : ℕ => (d : ℝ) ^ (-(1 - δ / 4))) := by
    intro ξ
    obtain ⟨C, X₀, hC⟩ := card_badSet_le ξ hδ H
    exact summable_of_card_le (ε := δ / 2) (by linarith) (by linarith) (by linarith) hC
  have hsum := summable_sum (s := Finset.univ) fun ξ _ => hS ξ
  by_contra hno
  push Not at hno
  have ha : IsUnit ((9239 : ℕ) : ZMod 18480) :=
    (ZMod.isUnit_iff_coprime 9239 18480).2 (by norm_num)
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div ha
  have hδ4 : 0 < δ / 4 := by linarith
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hsum.mul_left (4 / δ))
  · refine div_nonneg ?_ (Nat.cast_nonneg n)
    split_ifs
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ n
    · exact le_rfl
  · have hR0 : 0 ≤ ∑ ξ : DirichletCharacter ℂ 18480,
        (badSet ξ (1 / 2 + 9 * δ) H).indicator (fun d : ℕ => (d : ℝ) ^ (-(1 - δ / 4))) n :=
      Finset.sum_nonneg fun ξ _ => Set.indicator_nonneg (fun d _ => by positivity) n
    by_cases hn : n.Prime
    · by_cases hmod : (n : ZMod 18480) = ((9239 : ℕ) : ZMod 18480)
      · obtain ⟨ξ, z, hz1, hz2, hz⟩ := hno n hn hmod
        have hmem : n ∈ badSet ξ (1 / 2 + 9 * δ) H := ⟨hn, hmod, z, hβ'.trans hz1, hz2, hz⟩
        have hone := Finset.single_le_sum (f := fun ξ : DirichletCharacter ℂ 18480 =>
          (badSet ξ (1 / 2 + 9 * δ) H).indicator (fun d : ℕ => (d : ℝ) ^ (-(1 - δ / 4))) n)
          (fun ξ _ => Set.indicator_nonneg (fun d _ => by positivity) n) (Finset.mem_univ ξ)
        simp only [Set.indicator_of_mem hmem] at hone
        rw [if_pos hn, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 18480) = ((9239 : ℕ) : ZMod 18480)}) hmod,
          ArithmeticFunction.vonMangoldt_apply_prime hn]
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.pos
        have hlog : Real.log n ≤ (n : ℝ) ^ (δ / 4) / (δ / 4) :=
          Real.log_le_rpow_div hnpos.le hδ4
        have e : (n : ℝ) ^ (δ / 4) / (δ / 4) / n = 4 / δ * (n : ℝ) ^ (-(1 - δ / 4)) := by
          rw [show -(1 - δ / 4) = δ / 4 - 1 by ring, Real.rpow_sub_one hnpos.ne']
          field_simp
        calc Real.log n / n ≤ (n : ℝ) ^ (δ / 4) / (δ / 4) / n :=
              div_le_div_of_nonneg_right hlog hnpos.le
          _ = 4 / δ * (n : ℝ) ^ (-(1 - δ / 4)) := e
          _ ≤ 4 / δ * ∑ ξ : DirichletCharacter ℂ 18480,
              (badSet ξ (1 / 2 + 9 * δ) H).indicator (fun d : ℕ => (d : ℝ) ^ (-(1 - δ / 4))) n :=
              mul_le_mul_of_nonneg_left hone (by positivity)
      · rw [if_pos hn, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator_of_notMem (s := {n : ℕ | (n : ZMod 18480) = ((9239 : ℕ) : ZMod 18480)}) hmod,
          zero_div]
        positivity
    · rw [if_neg hn, zero_div]
      positivity

end

end AegisOmega.TwistSelect

namespace AegisOmega.DiscreteZL.Lift

/-- **`TwistSelection`**, proved: no hypothesis is left. -/
theorem twistSelection : TwistSelection := by
  unfold TwistSelection
  intro s β hβ hβs
  obtain ⟨d, hd, hmod, hgood⟩ := AegisOmega.TwistSelect.exists_good_prime hβ |s.im|
  refine ⟨⟨d, hd⟩, hmod, fun x hx ξ => ?_, fun ξ => ?_⟩
  · exact hgood ξ x (by simpa using hx.le) (by simp)
  · exact hgood ξ s hβs.le le_rfl

/-- `rh_of_samples` with `TwistSelection` discharged: only `SampleInput` is assumed. -/
theorem rh_of_sampleInput (h : SampleInput) : _root_.RiemannHypothesis :=
  rh_of_samples twistSelection h

end AegisOmega.DiscreteZL.Lift
