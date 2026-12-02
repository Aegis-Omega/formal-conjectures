import WeilPrimeSumCharacterV1
import ExactFarPrime

open AEGIS.WeilMixedClosureV2
open AEGIS.RHCanonicalFineLocalizationV1
open AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.WeilPrimeSumCharacterV1
open ExactFarPrime

namespace AEGIS.OptimusCharacterLedger

/-- Restrict the actual mixed prime samples to one unit class without
changing the finite support, index convention, or complex sign. -/
theorem supported_class_eq_character_average (q : ℕ) [NeZero q]
    {a : ZMod q} (ha : IsUnit a) {L : ℝ} {g : WeilCompactSmoothGV1}
    (d : FineLocalization L g) (b c : Fin (d.n / 64 + 1)) :
    (∑ n ∈ supportedPrimeIndices d b c,
      classTerm q a (mixed (macroPackets d b) (macroPackets d c)) n) =
    ((q.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ supportedPrimeIndices d b c,
        χ a⁻¹ * χ ((n + 1 : ℕ) : ZMod q) *
          WeilPrimeTermV1 (mixed (macroPackets d b) (macroPackets d c)) n := by
  classical
  simp_rw [classTerm_eq_character_average q ha]
  rw [← Finset.mul_sum, Finset.sum_comm]

end AEGIS.OptimusCharacterLedger

#print axioms AEGIS.OptimusCharacterLedger.supported_class_eq_character_average
