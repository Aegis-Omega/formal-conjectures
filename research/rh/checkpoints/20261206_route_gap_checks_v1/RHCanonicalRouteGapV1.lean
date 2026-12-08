import RHCanonicalFarSignedBoundV1
import RHCanonicalBlockBudgetV1

open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace AEGIS.RHCanonicalRouteGapV1

open AEGIS.WeilMixedAlgebraV2 AEGIS.WeilDisjointEnergyV2
open AEGIS.RHCanonicalFineLocalizationV1 AEGIS.RHCanonicalMacroLocalizationV1
open AEGIS.RHCanonicalFarSignedBoundV1

variable {L : ℝ} {g : WeilCompactSmoothGV1} (d : FineLocalization L g)

/-- What the two canonical modules give together, with every term named:
`P` = signed prime quadratic of `g`, `N` = near Archimedean sum,
`E` = macro energy, `R` = actual macro diagonal reserve. -/
theorem canonical_weil_upper :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤
      (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + macroNearArchSum d +
        (24 / 7 : ℝ) * macroEnergy d - macroDiagonalReserve d :=
  canonical_macro_arithmetic_upper_bound d

/-- The route closes the Weil sign exactly when `P + N + (24/7)·E ≤ R`. -/
theorem canonical_route_closes_if
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + macroNearArchSum d +
        (24 / 7 : ℝ) * macroEnergy d ≤ macroDiagonalReserve d) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 := by
  linarith [canonical_weil_upper d]

/-- Using only the proven reserve `(1/10)·E ≤ R`, the route still needs
`P + N ≤ -(233/70)·E`: the far Archimedean price alone is 240/7 times the
proven per-block margin. -/
theorem canonical_route_with_proven_reserve
    (h : (WeilPrimeSumV1 (WeilAutocorrelationV1 g)).re + macroNearArchSum d ≤
        -((233 / 70 : ℝ) * macroEnergy d)) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤ 0 := by
  have hR := AEGIS.RHCanonicalBlockBudgetV1.canonical_macro_diagonal_budget d
  linarith [canonical_weil_upper d]

theorem far_price_over_margin : (24 / 7 : ℝ) / (1 / 10) = 240 / 7 := by norm_num

end AEGIS.RHCanonicalRouteGapV1

#print axioms AEGIS.RHCanonicalRouteGapV1.canonical_weil_upper
#print axioms AEGIS.RHCanonicalRouteGapV1.canonical_route_closes_if
#print axioms AEGIS.RHCanonicalRouteGapV1.canonical_route_with_proven_reserve
