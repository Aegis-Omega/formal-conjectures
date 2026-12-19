import AegisPlacesV1
open AegisOmega.Discrete.Lift
#check New.eventually_exists_data
#check New.Data.totalRemainder_eq
#check samples_of_nodes
#check frame_cost
#check rh_of_sparse
#print _root_.RiemannHypothesis
example : _root_.RiemannHypothesis := by
  apply rh_of_sparse
  apply samples_of_nodes
