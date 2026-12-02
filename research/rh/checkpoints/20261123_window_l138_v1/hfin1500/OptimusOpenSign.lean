import WeilPrimeDistanceBandsV1

open AEGIS.RHCanonicalFineLocalizationV1
open AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1
open AEGIS.RHCanonicalNearArchBudgetV1
open AEGIS.WeilMixedClosureV2
open AEGIS.WeilPrimeDistanceBandsV1
open ExactFarPrime

example (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 := by
  let d := canonicalPacketLocalization g hm
  have band (b c b' c' : Fin (d.n / 64 + 1)) {n : ℕ}
      (h : n ∈ supportedPrimeIndices d b c) (h' : n ∈ supportedPrimeIndices d b' c') :
      Nat.dist (Nat.dist b.val c.val) (Nat.dist b'.val c'.val) ≤ 2 :=
    prime_distance_bands d b c b' c' h h'
  rw [NearFarReplay.actualPacketArithmeticIdentity g hm]
  change (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + macroFarArchSum d +
    macroDiagonalReserve d - macroNearPairReserve d - macroEndpointReserve d ≤ 0
  rw [sub_sub, sub_nonpos, actualPacketPrimeLedger g hm]
  simp only [Complex.re_sum]
  done
