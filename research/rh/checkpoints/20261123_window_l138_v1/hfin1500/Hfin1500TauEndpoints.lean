import Hfin1500EntryBounds

open AEGIS.CvSRowTailV1
open AEGIS.CvSTauPrimeL12V1 (tau_neg tau_zero)

namespace AEGIS.Hfin1500Binding

/-- The exact rational round-to-nearest value used to form Et. -/
theorem entryCq_matches_generator :
    entryCq = ⌊(13 / 8 : ℚ) * 2 ^ 64 * 2 ^ 70 / (2 * 11651972255721781414236) + 1 / 2⌋ := by
  decide +kernel

/-- The exact signed midpoint numerator used by the τ array in the generator. -/
def tauNumerator (lo hi : ℕ → ℤ) (n : ℤ) : ℤ :=
  if n = 0 then 0 else if n < 0 then -(lo n.natAbs + hi n.natAbs)
  else lo n.natAbs + hi n.natAbs

/-- The positive table supplies every signed τ in the finite row range.
The zero term is independent of the input table. -/
theorem tauNumerator_error {M NP : ℕ} {lo hi : ℕ → ℤ} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hbox : ∀ k : ℕ, 1 ≤ k → k ≤ NP →
      (lo k : ℝ) / 2 ^ 48 ≤ tau M (13 / 8) (k : ℤ) ∧
        tau M (13 / 8) (k : ℤ) ≤ (hi k : ℝ) / 2 ^ 48)
    (hrad : ∀ k : ℕ, 1 ≤ k → k ≤ NP → ((hi k - lo k : ℤ) : ℝ) / 2 ^ 49 ≤ ρ)
    {n : ℤ} (hn : n.natAbs ≤ NP) :
    |tau M (13 / 8) n - (tauNumerator lo hi n : ℝ) / 2 ^ 49| ≤ ρ := by
  by_cases hz : n = 0
  · subst n
    simpa [tauNumerator, tau_zero] using hρ
  have hk : 1 ≤ n.natAbs := by omega
  obtain ⟨hlo, hhi⟩ := hbox n.natAbs hk hn
  have h := (midpoint_error _ _ hlo hhi).trans (hrad _ hk hn)
  by_cases hs : n < 0
  · have he : -((n.natAbs : ℕ) : ℤ) = n := by omega
    have ht : tau M (13 / 8) n = -tau M (13 / 8) (n.natAbs : ℤ) := by
      rw [← tau_neg, he]
    rw [tauNumerator, if_neg hz, if_pos hs, ht, Int.cast_neg, neg_div, neg_sub_neg, abs_sub_comm]
    exact h
  · have he : ((n.natAbs : ℕ) : ℤ) = n := by omega
    simpa only [tauNumerator, if_neg hz, if_neg hs, he] using h

end AEGIS.Hfin1500Binding

#print axioms AEGIS.Hfin1500Binding.tauNumerator_error
#print axioms AEGIS.Hfin1500Binding.entryCq_matches_generator
