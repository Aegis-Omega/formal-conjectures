import AegisGeometryV1
import AegisNodeExistenceV1

/-!
# Riemann hypothesis from selected discrete Riesz nodes

The price and the two auxiliary bounds use one datum from
`eventually_exists_large_node`. The geometric price uses the auxiliary
results of Levent Alpöge in the pinned Anthropic readable edition.
-/

namespace AegisOmega.Discrete.Lift
open Filter

theorem selected_node_price : SelectedNodePrice := by
  intro d hd hmod ε he he'
  filter_upwards [eventually_exists_large_node (sparseParameters d hmod) he he'] with r hr
  obtain ⟨D,hx,hy,hl,hL⟩ := hr
  exact ⟨D,hx,hy,hl,price_of_logB D hL⟩

#print axioms selected_node_price

end AegisOmega.Discrete.Lift

theorem AegisOmega.riemannHypothesis : _root_.RiemannHypothesis :=
  AegisOmega.Discrete.Lift.rh_of_sparse
    (AegisOmega.Discrete.Lift.samples_of_nodes AegisOmega.Discrete.Lift.selected_node_price)

#check AegisOmega.riemannHypothesis
#print axioms AegisOmega.riemannHypothesis
