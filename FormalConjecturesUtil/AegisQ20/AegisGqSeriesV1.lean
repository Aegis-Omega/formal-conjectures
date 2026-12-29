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
AEGIS (ZL lane), Mathlib only, no grh-lean import. Module port of
research/rh/aegis_math/evidence/zl01/AegisGqSeriesV1.lean (ZL-08a): header and imports only.
-/

module

public import FormalConjecturesUtil.AegisQ20.AegisGqAnalyticV1

@[expose] public section

-- One theorem of the unchanged body includes an unused section instance.
set_option linter.unusedSectionVars false

/-!
# AEGIS Ω: the Dirichlet series of `G_q`

Mathlib and `AegisGqAnalyticV1` only. For an odd prime `d`, `q ≥ 1` coprime to `d`, and
`Re s > 1`,

`∑ λ(n) n^{−s} = s / (φ(q) (s − 1)) + G_q(s)`,  `λ(n) = Λ(n) [n ≡ 1 mod q] (1 − (n/d))`.

Inputs: Mathlib's `residueClass_apply` (orthogonality), `LSeries_twist_vonMangoldt_eq`,
`deriv_LFunctionTrivChar₁_apply_of_ne_one`, `quadraticChar_exists_neg_one` and the Chinese
remainder theorem (for `ψ (·/d) ≠ 1`).
-/

namespace AegisOmega.GqAnalytic
open Complex DirichletCharacter ArithmeticFunction
open scoped LSeries.notation
noncomputable section

variable {q : ℕ} [NeZero q] (d : ℕ) [Fact d.Prime]

lemma quadTwist_apply (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    quadTwist ψ d n = ψ n * ((chiK d n : ℤ) : ℂ) := by
  unfold quadTwist
  rw [MulChar.mul_apply]
  by_cases hc : n.Coprime (q * d)
  · have h1 : IsCoprime (n : ℤ) ((q * d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
    have e1 := changeLevel_eq_cast_of_dvd' ψ (⟨d, rfl⟩ : q ∣ q * d) h1
    have e2 := changeLevel_eq_cast_of_dvd' ((chiK d).ringHomComp (algebraMap ℤ ℂ))
      (by simp : d ∣ q * d) h1
    simp only [Int.cast_natCast] at e1 e2
    rw [e1, e2, MulChar.ringHomComp_apply]
    simp
  · have hu : ¬ IsUnit ((n : ZMod (q * d))) := by
      rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu, zero_mul]
    rcases Nat.coprime_mul_iff_right.not.mp hc |> not_and_or.mp with h | h
    · rw [MulChar.map_nonunit ψ (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [show chiK d n = 0 from MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
      simp

lemma quadTwist_ne_one (hd2 : d ≠ 2) (hcop : q.Coprime d) (ψ : DirichletCharacter ℂ q) :
    quadTwist ψ d ≠ 1 := by
  intro h
  have hch : ringChar (ZMod d) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨b, hb⟩ := quadraticChar_exists_neg_one hch
  obtain ⟨n, hn1, hn2⟩ := Nat.chineseRemainder hcop 1 b.val
  have hq : (n : ZMod q) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hn1
  have hdd : (n : ZMod d) = b := by
    rw [← ZMod.natCast_zmod_val b, ZMod.natCast_eq_natCast_iff]; exact hn2
  have hv : quadTwist ψ d n = -1 := by
    rw [quadTwist_apply, hq, MulChar.map_one, one_mul]
    simp only [chiK, hdd, hb]
    simp
  rw [h] at hv
  by_cases hu : IsUnit ((n : ZMod (q * d)))
  · rw [MulChar.one_apply hu] at hv; norm_num at hv
  · rw [MulChar.map_nonunit _ hu] at hv; norm_num at hv

lemma logDeriv_entL_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (s : ℂ) : logDeriv (entL χ) s = deriv (LFunction χ) s / LFunction χ s := by
  have : entL χ = LFunction χ := by unfold entL; rw [if_neg hχ]
  rw [this]; rfl

lemma logDeriv_entL_one {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    logDeriv (entL (1 : DirichletCharacter ℂ N)) s =
      1 / (s - 1) + deriv (LFunction (1 : DirichletCharacter ℂ N)) s /
        LFunction (1 : DirichletCharacter ℂ N) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hL : LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs.le
  have he : entL (1 : DirichletCharacter ℂ N) = LFunctionTrivChar₁ N := by
    unfold entL; rw [if_pos rfl]
  rw [he, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1,
    LFunctionTrivChar₁, Function.update_of_ne hs1]
  field_simp
  ring

/-- `λ(n) = Λ(n) [n ≡ 1 mod q] (1 − (n/d))`. -/
def lamK (q : ℕ) (n : ℕ) : ℝ :=
  vonMangoldt.residueClass (1 : ZMod q) n * (1 - (chiK d n : ℝ))

lemma lamK_apply (n : ℕ) :
    (lamK d q n : ℂ) = (Nat.totient q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      (ψ n * (Λ n : ℂ) - quadTwist ψ d n * (Λ n : ℂ)) := by
  have hr := vonMangoldt.residueClass_apply (q := q) (a := 1) isUnit_one n
  simp only [ZMod.inv_one, MulChar.map_one, one_mul] at hr
  rw [lamK, Complex.ofReal_mul, hr]
  simp only [quadTwist_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]
  push_cast
  ring

theorem LSeries_lamK (hd2 : d ≠ 2) (hcop : q.Coprime d) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (lamK d q n : ℂ)) s =
      s / ((Nat.totient q : ℂ) * (s - 1)) + Gq d q s := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hfun : (fun n => (lamK d q n : ℂ)) = (Nat.totient q : ℂ)⁻¹ •
      ∑ ψ : DirichletCharacter ℂ q, ((↗ψ * ↗Λ) - (↗(quadTwist ψ d) * ↗Λ)) := by
    funext n
    rw [lamK_apply]
    simp [Finset.sum_apply]
  have hsum : ∀ ψ : DirichletCharacter ℂ q,
      LSeriesSummable ((↗ψ * ↗Λ) - (↗(quadTwist ψ d) * ↗Λ)) s := fun ψ =>
    (LSeriesSummable_twist_vonMangoldt ψ hs).sub
      (LSeriesSummable_twist_vonMangoldt (quadTwist ψ d) hs)
  rw [hfun, LSeries_smul, LSeries_sum (fun ψ _ => hsum ψ)]
  have hterm : ∀ ψ : DirichletCharacter ℂ q,
      LSeries ((↗ψ * ↗Λ) - (↗(quadTwist ψ d) * ↗Λ)) s =
        (logDeriv (entL (quadTwist ψ d)) s - logDeriv (entL ψ) s) +
          (if ψ = 1 then 1 / (s - 1) else 0) := by
    intro ψ
    rw [LSeries_sub (LSeriesSummable_twist_vonMangoldt ψ hs)
      (LSeriesSummable_twist_vonMangoldt _ hs),
      LSeries_twist_vonMangoldt_eq ψ hs, LSeries_twist_vonMangoldt_eq _ hs,
      ← deriv_LFunction_eq_deriv_LSeries _ hs, ← deriv_LFunction_eq_deriv_LSeries _ hs,
      ← LFunction_eq_LSeries _ hs, ← LFunction_eq_LSeries _ hs,
      logDeriv_entL_ne_one (quadTwist_ne_one d hd2 hcop ψ)]
    split_ifs with h
    · subst h; rw [logDeriv_entL_one hs]; ring
    · rw [logDeriv_entL_ne_one h]; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Gq]
  field_simp
  ring

end
end AegisOmega.GqAnalytic

#print axioms AegisOmega.GqAnalytic.LSeries_lamK
