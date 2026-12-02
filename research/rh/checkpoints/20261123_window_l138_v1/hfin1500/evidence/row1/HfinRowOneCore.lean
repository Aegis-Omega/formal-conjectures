import Hfin1500PackedSound

namespace AEGIS.Hfin1500RowOne
open AEGIS.Hfin1500Binding AEGIS.CvSPackedGramV1

/-- Row 1 of the triangular factor has only two possibly nonzero entries. -/
def residual : ℕ → List (ℤ × ℕ × ℤ × ℤ) → ℤ
  | _, [] => 0
  | j, (p, d, l0, l1) :: rest =>
    errAt 1694784494023919104 1 j (-197175216730610 * l0 + 234460144351544 * l1)
      (packedInterval p 20 d) + residual (j+1) rest

theorem residual_append (j : ℕ) (xs ys : List (ℤ × ℕ × ℤ × ℤ)) :
    residual j (xs ++ ys) = residual j xs + residual (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => simp [residual]
  | cons x xs ih =>
    rcases x with ⟨p, d, l0, l1⟩
    simp only [List.cons_append, residual, List.length_cons, ih, add_assoc, Nat.add_comm]

end AEGIS.Hfin1500RowOne
