import AegisComparisonV1

/-!
# Riemann's hypothesis via discrete one-sided Riesz samples

The finite geometric inputs and the auxiliary twist and prime estimates
are credited in the imported modules. No imported final RH theorem is used.
-/

namespace AegisOmega
open Discrete.Lift

theorem riemannHypothesis : _root_.RiemannHypothesis := by
  apply rh_of_sparse
  apply samples_of_nodes
  intro P D _ _
  exact fourth_power_cost D

#check riemannHypothesis
#print _root_.RiemannHypothesis
#print riemannHypothesis
#print axioms riemannHypothesis

end AegisOmega
