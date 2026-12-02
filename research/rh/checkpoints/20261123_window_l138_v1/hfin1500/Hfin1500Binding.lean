import CvSGramTail2V1
import Hfin1500Rows

open scoped BigOperators ComplexConjugate
open AEGIS.CvSRowTailV1 AEGIS.CvSCrossCertV1 AEGIS.CvSLowBlockMatrixV1
open AEGIS.CvSGramTail2V1 AEGIS.CvSMomentBasisV1

namespace AEGIS.Hfin1500Binding

noncomputable def rowEntry (M : ℕ) (n a : ℤ) : ℝ :=
  if n = a then 2 * Real.pi * cvsEntry M (13 / 8) n a
  else (13 / 8) / Real.pi * ((tau M (13 / 8) n - tau M (13 / 8) a) / (n - a))

theorem rowEntry_eq (M : ℕ) (n a : ℤ) :
    rowEntry M n a = 2 * Real.pi * cvsEntry M (13 / 8) n a := by
  by_cases h : n = a
  · exact if_pos h
  · rw [rowEntry, if_neg h, cvsEntry_off M (by norm_num) h]
    field_simp [Real.pi_ne_zero]

theorem crossRow_eq (M : ℕ) (F : Finset ℤ) (u : ℤ → ℂ) (a : ℤ) :
    crossRow M (13 / 8) F u a = ∑ n ∈ F, u n * (rowEntry M n a : ℂ) := by
  unfold crossRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [rowEntry_eq, cvsEntry_symm M (by norm_num : (0 : ℝ) < 13 / 8) a n]
  push_cast
  ring

/-- The unscaled low quadratic used by the consumer. -/
noncomputable def lowForm {p : ℕ} (M : ℕ) (ι : Fin p → ℤ) (c : Fin p → ℂ) : ℝ :=
  (∑ a ∈ lowFreq (fun i => sinSqSupport (ι i)), ∑ b ∈ lowFreq (fun i => sinSqSupport (ι i)),
    lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c a *
      conj (lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c b) *
        (cvsEntry M (13 / 8) a b : ℂ)).re

/-- Candidate shared budget at κ = 63. The certificate must bind to this
normalization if it uses 63 times the unscaled low form. -/
noncomputable def brow63 {p : ℕ} (M : ℕ) (ι : Fin p → ℤ) (c : Fin p → ℂ) : ℝ :=
  63 * lowForm M ι c

/-- Division by the consumer's two factors at the reference κ = 63. -/
theorem brow63_div_scale {p : ℕ} (M : ℕ) (ι : Fin p → ℤ) (c : Fin p → ℂ) :
    brow63 M ι c / (2 * Real.pi * (13 / 8)) /
      (63 / ((2 * Real.pi) ^ 2 * (13 / 8))) = 2 * Real.pi * lowForm M ι c := by
  unfold brow63
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The pin's hfin, with LT = 13/8 and NP = 1500. The atom enumeration,
row correction and Brow are shared parameters of the two premises. -/
def Hfin {p : ℕ} (M : ℕ) (ι : Fin p → ℤ) (Tτ ε : ℝ)
    (lam : (Fin p → ℂ) → Fin p → ℂ) (Brow : (Fin p → ℂ) → ℝ) : Prop :=
  ∀ c, (∑ a ∈ Finset.Icc (-1500 : ℤ) 1500,
    ‖crossRow M (13 / 8) (lowFreq fun i => sinSqSupport (ι i))
        (lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c) a -
      ∑ i, lam c i *
        atomRow (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) i a‖ ^ 2) +
    gramTail2 M (13 / 8) (lowFreq fun i => sinSqSupport (ι i))
      (lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c) Tτ ε 1500 ≤ Brow c

theorem hfin_iff_indexed {p : ℕ} (M : ℕ) (ι : Fin p → ℤ) (Tτ ε : ℝ)
    (lam : (Fin p → ℂ) → Fin p → ℂ) (Brow : (Fin p → ℂ) → ℝ) :
    Hfin M ι Tτ ε lam Brow ↔
      ∀ c, (∑ a : Fin 3001,
        ‖(∑ n ∈ lowFreq (fun i => sinSqSupport (ι i)),
          lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c n *
            (rowEntry M n (rowIndex a) : ℂ)) -
          ∑ i, lam c i *
            atomRow (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) i (rowIndex a)‖ ^ 2) +
        gramTail2 M (13 / 8) (lowFreq fun i => sinSqSupport (ι i))
          (lowCoeff (13 / 8) (fun i => sinSqSupport (ι i)) (fun i => sinSqWeight (ι i)) c) Tτ ε 1500 ≤
            Brow c := by
  unfold Hfin
  simp_rw [crossRow_eq]
  simp_rw [sum_rows]

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.hfin_iff_indexed
