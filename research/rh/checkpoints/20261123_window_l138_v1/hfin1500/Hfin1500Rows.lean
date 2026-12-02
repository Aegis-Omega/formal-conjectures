import Mathlib

open scoped BigOperators

namespace AEGIS.Hfin1500Binding

def rowIndex (i : Fin 3001) : ℤ := (i.val : ℤ) - 1500

theorem sum_rows (f : ℤ → ℝ) :
    (∑ a ∈ Finset.Icc (-1500 : ℤ) 1500, f a) = ∑ i : Fin 3001, f (rowIndex i) := by
  symm
  refine Finset.sum_bij (fun i _ => rowIndex i) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    simp only [Finset.mem_Icc, rowIndex]
    omega
  · intro i _ j _ h
    apply Fin.ext
    unfold rowIndex at h
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    let i : Fin 3001 := ⟨(a + 1500).toNat, by omega⟩
    exact ⟨i, Finset.mem_univ i, by dsimp [i, rowIndex]; omega⟩
  · intro i _
    rfl

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.sum_rows
