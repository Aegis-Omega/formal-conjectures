/-
AEGIS Ω. Finite products, in the original AegisERH.Brauer normalizations.
Each coefficient comparison uses prime powers, including the ramified primes.
-/
import AegisBrauerPrimesV1
import Mathlib.NumberTheory.LSeries.Dirichlet
open AegisERH.Brauer NumberField ArithmeticFunction IsDedekindDomain TauCeti Finset
open scoped NumberField Classical
noncomputable section
namespace AegisOmega.BrauerSum

variable {ι κ : Type*} (E : ι → Type*) [∀ i, Field (E i)] [∀ i, NumberField (E i)]

abbrev seriesCoeff (i : ι) : ArithmeticFunction ℂ :=
  normCoeff (E i) (1 : IdealArithmeticFunction (E i))

lemma prod_mult (S : Finset ι) : IsMultiplicative (∏ i ∈ S, seriesCoeff E i) :=
  prod_induction _ IsMultiplicative (fun _ _ hf hg => hf.mul hg) isMultiplicative_one
    (fun i _ => isMultiplicative_normCoeff_one (E i))

lemma prod_local (S : Finset ι) (v : HeightOneSpectrum (𝓞 ℚ)) (hp : Nat.Prime (Ideal.absNorm v.asIdeal)) (k : ℕ) :
    (∏ i ∈ S, seriesCoeff E i) (Ideal.absNorm v.asIdeal ^ k) =
      localFactor v (∑ i ∈ S, ratResDeg (E i) v) (Ideal.absNorm v.asIdeal ^ k) := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp [localFactor]
  | @insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha, localFactor_add]
    exact mul_apply_prime_pow_congr hp
      (normCoeff_one_apply_prime_pow_eq_localFactor (E a) v) ih k

theorem prod_coeff (F : κ → Type*) [∀ j, Field (F j)] [∀ j, NumberField (F j)]
    (S : Finset ι) (T : Finset κ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ∑ i ∈ S, ratResDeg (E i) v = ∑ j ∈ T, ratResDeg (F j) v) :
    (∏ i ∈ S, seriesCoeff E i) = ∏ j ∈ T, seriesCoeff F j := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (prod_mult E S) _ (prod_mult F T)]
  intro p k hp
  obtain ⟨v,hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  subst p
  rw [prod_local E S v hp,prod_local F T v hp,h]

lemma prod_series (S : Finset ι) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ⇑(∏ i ∈ S, seriesCoeff E i) s ∧
    LSeries ⇑(∏ i ∈ S, seriesCoeff E i) s = ∏ i ∈ S, dedekindZeta (E i) s := by
  induction S using Finset.induction_on with
  | empty =>
    have δ : ⇑(1 : ArithmeticFunction ℂ) = LSeries.delta := ArithmeticFunction.one_eq_delta
    rw [Finset.prod_empty, Finset.prod_empty, δ, LSeries_delta]
    refine ⟨?_,rfl⟩
    apply summable_of_ne_finset_zero (s:={1})
    intro n hn
    rw [LSeries.term_delta, ite_eq_right (by simpa using hn : n ≠ 1)]
  | @insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have h := LSeriesSummable_normCoeff (E a) hs
    refine ⟨LSeriesSummable_mul h ih.1,?_⟩
    rw [LSeries_mul' h ih.1, ih.2,dedekindZeta_eq_LSeries_normCoeff]

#print axioms prod_coeff
#print axioms prod_series
end AegisOmega.BrauerSum
