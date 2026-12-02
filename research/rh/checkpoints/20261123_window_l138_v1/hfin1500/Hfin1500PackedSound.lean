import CvSPackedGramV1

open Finset AEGIS.CvSPackedGramV1 AEGIS.RHFixIntervalV1
open scoped ComplexConjugate

namespace AEGIS.Hfin1500Binding
set_option exponentiation.threshold 600

/-- q = 96 checks the matrix at scale 2⁻⁵¹² after diagonal congruence.
The residual enclosure has integer endpoints separated by one ulp. -/
def packedInterval (x : ℤ) (di dj : ℕ) : Iv :=
  let a := x / (2 ^ (416 + di + dj))
  ⟨a, a + 1⟩

theorem packedInterval_mem (x : ℤ) (di dj : ℕ) :
    (packedInterval x di dj).Mem 96 ((x : ℝ) / 2 ^ (512 + di + dj)) := by
  let s : ℕ := 416 + di + dj
  have hpos : (0 : ℤ) < 2 ^ s := by positivity
  have h1 : (x / 2 ^ s : ℤ) * 2 ^ s ≤ x := Int.ediv_mul_le _ hpos.ne'
  have h2 : x ≤ (x / 2 ^ s + 1 : ℤ) * 2 ^ s :=
    (Int.lt_ediv_add_one_mul_self _ hpos).le
  have hs : (512 + di + dj : ℕ) = s + 96 := by dsimp [s]; omega
  change ((x / 2 ^ s : ℤ) : ℝ) / 2 ^ 96 ≤ (x : ℝ) / 2 ^ (512 + di + dj) ∧
    (x : ℝ) / 2 ^ (512 + di + dj) ≤ (((x / 2 ^ s : ℤ) + 1 : ℤ) : ℝ) / 2 ^ 96
  rw [hs, pow_add (2 : ℝ) s 96, ← div_div]
  constructor
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h1
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h2

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
  rfl

/-- Transfer the actual packed check to the original scale 2⁻⁵²⁸.
The packed check and the symmetry of the supplied integer matrix are inputs. -/
theorem packed_check_to_Pint {n b B : ℕ} {eps eta : ℤ}
    (Pint : Fin n → Fin n → ℤ) (dd : Fin n → ℕ) (L : List (List ℤ))
    (hsymm : ∀ i j, Pint i j = Pint j i) (hmargin : eta ≤ eps)
    (hcheck : check b B n eps eta L
      (List.ofFn fun i => List.ofFn fun j => packedInterval (Pint i j) (dd i) (dd j)) = true)
    (c : Fin n → ℂ) :
    0 ≤ (∑ i, ∑ j, c i * conj (c j) * (((Pint i j : ℝ) / 2 ^ 528 : ℝ) : ℂ)).re := by
  let A (i j : Fin n) : ℝ := (Pint i j : ℝ) / 2 ^ (512 + dd i + dd j)
  have hA (i j : Fin n) : A i j = A j i := by
    simp only [A, hsymm i j]
    congr 2
    omega
  let I := List.ofFn fun i => List.ofFn fun j => packedInterval (Pint i j) (dd i) (dd j)
  have hI (i j : Fin n) : (Im I i j).Mem 96 (A i j) := by
    simpa only [Im, I, getD_ofFn] using packedInterval_mem (Pint i j) (dd i) (dd j)
  let v (i : Fin n) : ℂ := c i * ((2 : ℝ) ^ dd i : ℝ)
  have h := quad_lower_complex 96 b B eps eta L I hcheck A hA hI v
  have margin : 0 ≤ ((eps - eta : ℤ) : ℝ) * ∑ i, ‖v i‖ ^ 2 :=
    mul_nonneg (by exact_mod_cast sub_nonneg.mpr hmargin) (sum_nonneg fun _ _ => sq_nonneg _)
  have positive : 0 ≤ (∑ i, ∑ j, v i * conj (v j) * (A i j : ℂ)).re :=
    (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ 96)).mp (margin.trans h)
  have expand : (∑ i, ∑ j, v i * conj (v j) * (A i j : ℂ)) =
      ((((2 : ℝ) ^ 16 : ℝ) : ℂ)) *
      ∑ i, ∑ j, c i * conj (c j) * (((Pint i j : ℝ) / 2 ^ 528 : ℝ) : ℂ) := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have hden : (2 : ℝ) ^ (512 + dd i + dd j) = 2 ^ 512 * 2 ^ dd i * 2 ^ dd j := by
      rw [pow_add, pow_add]
    simp only [v, A, map_mul, Complex.conj_ofReal, hden]
    push_cast
    field_simp
  rw [expand, Complex.re_ofReal_mul] at positive
  exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ 16)).mp positive

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.packedInterval_mem
#print axioms AEGIS.Hfin1500Binding.packed_check_to_Pint
