import AegisRiemannV1
import AegisPhaseV1
import AegisDenseComparisonV1
import AegisPrimitiveV1

set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs false
set_option maxHeartbeats 4000000

#print _root_.RiemannHypothesis

/- AegisDiscreteV1 -/
#print AegisOmega.Discrete.pref
#check @AegisOmega.Discrete.prefix_zero
#check @AegisOmega.Discrete.prefix_succ
#check @AegisOmega.Discrete.prefix_sub
#check @AegisOmega.Discrete.cpow_short
#print AegisOmega.Discrete.remTerm
#check @AegisOmega.Discrete.rem_bound
#check @AegisOmega.Discrete.rem_diff
#print AegisOmega.Discrete.embed
#print AegisOmega.Discrete.Moderate
#check @AegisOmega.Discrete.Moderate.next
#check @AegisOmega.Discrete.Moderate.abscissa
#check @AegisOmega.Discrete.Moderate.sum
#print AegisOmega.Discrete.etaDomain
#check @AegisOmega.Discrete.eta_open
#print AegisOmega.Discrete.piece
#print AegisOmega.Discrete.remainder
#check @AegisOmega.Discrete.piece_diff
#check @AegisOmega.Discrete.piece_bound
#check @AegisOmega.Discrete.remainder_diff
#check @AegisOmega.Discrete.piece_sum
#check @AegisOmega.Discrete.step
#print AegisOmega.Discrete.Lift.harmonicMass
#print AegisOmega.Discrete.Lift.slope
#print AegisOmega.Discrete.Lift.area
#check @AegisOmega.Discrete.Lift.slope_zero
#check @AegisOmega.Discrete.Lift.area_formula
#check @AegisOmega.Discrete.Lift.mass_area
#check @AegisOmega.Discrete.Lift.sum_mass
#print AegisOmega.Discrete.Lift.correction
#check @AegisOmega.Discrete.Lift.tilt
#check @AegisOmega.Discrete.Lift.correction_diff
#print AegisOmega.Discrete.Lift.endpoint
#check @AegisOmega.Discrete.Lift.corrected_piece
#check @AegisOmega.Discrete.Lift.correction_one

/- AegisObstructionV1 -/
#check @AegisOmega.Discrete.landau
#check @AegisOmega.Discrete.shifted
#print AegisOmega.Discrete.Lift.density
#check @AegisOmega.Discrete.Lift.density_pos
#print AegisOmega.Discrete.Lift.flow
#print AegisOmega.Discrete.Lift.offset
#print AegisOmega.Discrete.Lift.volume
#check @AegisOmega.Discrete.Lift.flow_zero
#check @AegisOmega.Discrete.Lift.inv_sum
#check @AegisOmega.Discrete.Lift.harmonic_shift
#check @AegisOmega.Discrete.Lift.small_log
#check @AegisOmega.Discrete.Lift.flow_small
#check @AegisOmega.Discrete.Lift.slope_small
#check @AegisOmega.Discrete.Lift.prime_node
#check @AegisOmega.Discrete.Lift.pref_flow
#print AegisOmega.Discrete.Lift.centre
#check @AegisOmega.Discrete.Lift.normalize
#check @AegisOmega.Discrete.Lift.node_interval
#check @AegisOmega.Discrete.Lift.meromorphic_path
#print AegisOmega.Discrete.Lift.residual
#print AegisOmega.Discrete.Lift.numerator
#check @AegisOmega.Discrete.Lift.residual_analytic
#check @AegisOmega.Discrete.Lift.numerator_one
#check @AegisOmega.Discrete.Lift.numerator_meromorphic
#check @AegisOmega.Discrete.Lift.translate
#print AegisOmega.Discrete.Lift.output
#check @AegisOmega.Discrete.Lift.analytic_output
#check @AegisOmega.Discrete.Lift.germ
#print AegisOmega.Discrete.Lift.twistFree
#print AegisOmega.Discrete.Lift.countZeros
#print AegisOmega.Discrete.Lift.leading
#check @AegisOmega.Discrete.Lift.leading_term
#check @AegisOmega.Discrete.Lift.zero_count
#check @AegisOmega.Discrete.Lift.numerator_regular
#check @AegisOmega.Discrete.Lift.no_zero_inside
#check @AegisOmega.Discrete.Lift.interior_value
#check @AegisOmega.Discrete.Lift.from_right
#check @AegisOmega.Discrete.Lift.positives
#check @AegisOmega.Discrete.Lift.edge_regular
#check @AegisOmega.Discrete.Lift.left_forbidden
#check @AegisOmega.Discrete.Lift.negative_part
#print AegisOmega.Discrete.Lift.Cap
#print AegisOmega.Discrete.Lift.surplus
#check @AegisOmega.Discrete.Lift.cap_convergence
#check @AegisOmega.Discrete.Lift.no_zero_of_cap

/- AegisMeshV1 -/
#check @AegisOmega.Discrete.spacing
#check @AegisOmega.Discrete.choose_side
#check @AegisOmega.Discrete.Lift.tangent
#print AegisOmega.Discrete.Lift.Corners
#check @AegisOmega.Discrete.Lift.fill
#check @AegisOmega.Discrete.Lift.upper_of_corners
#check @AegisOmega.Discrete.Lift.cap_of_corners
#print AegisOmega.Discrete.Lift.SampleInput
#check @AegisOmega.Discrete.Lift.residue_class
#check @AegisOmega.Discrete.Lift.in_class
#check @AegisOmega.Discrete.Lift.zero_exclusion
#check @AegisOmega.Discrete.Lift.rh_of_samples

/- AegisPriceV1 -/
#check @AegisOmega.Discrete.Lift.rank_price
#check @AegisOmega.Discrete.Lift.absorb_defect
#check @AegisOmega.Discrete.Lift.two_logs
#print AegisOmega.Discrete.Lift.charge
#check @AegisOmega.Discrete.Lift.index_cost
#check @AegisOmega.Discrete.Lift.charge_le
#check @AegisOmega.Discrete.Lift.fourth_law
#check @AegisOmega.Discrete.Lift.normalize_places
#check @AegisOmega.Discrete.Lift.scale_cost
#check @AegisOmega.Discrete.Lift.slope_growth
#check @AegisOmega.Discrete.Lift.stabilize
#check @AegisOmega.Discrete.Lift.secondary
#print AegisOmega.Discrete.Lift.Paid
#print AegisOmega.Discrete.Lift.SparsePrice
#check @AegisOmega.Discrete.Lift.lift_paid
#check @AegisOmega.Discrete.Lift.samples_of_sparse
#check @AegisOmega.Discrete.Lift.rh_of_sparse

/- AegisFrameV1 -/
#check @AegisOmega.Discrete.Lift.pick_images
#check @AegisOmega.Discrete.Lift.frame_cost

/- AegisPlacesV1 -/
#check @AegisOmega.Discrete.Lift.main_dominates
#check @AegisOmega.Discrete.Lift.node_of_balance
#check @AegisOmega.Discrete.Lift.samples_of_nodes

/- AegisComparisonV1 -/
#check @AegisOmega.Discrete.Lift.comparison
#check @AegisOmega.Discrete.Lift.fourth_power_cost

/- AegisRiemannV1 -/
#check @AegisOmega.riemannHypothesis

/- AegisControlsV1 -/
#check @AegisOmega.Discrete.Lift.Controls.linear_fails
#check @AegisOmega.Discrete.Lift.Controls.sublinear
#check @AegisOmega.Discrete.Lift.Controls.rank_one
#check @AegisOmega.Discrete.Lift.Controls.opposite_sides

/- AegisPhaseV1 -/
#check @AegisOmega.Discrete.Lift.Controls.shift_flow
#check @AegisOmega.Discrete.Lift.Controls.wrong_mass
#check @AegisOmega.Discrete.Lift.Controls.wrong_sign

/- Unconditional external interfaces -/
#print New.lambdaKResidueClass
#print New.logDerivMean
#print New.primeRemainder
#print New.lambdaKSum
#print New.Data.totalRemainder
#print New.Data.errorUnit
#check @New.exists_entireL_quadTwist_ne_zero
#check @New.tendsto_primeRemainder
#check @New.eventually_abs_primeRemainder_le
#check @New.eventually_exists_data
#check @New.Data.totalRemainder_eq
#check @New.Data.f_eq_card_aPlaces_mul
#check @New.Data.towerDeg_le_card_bPlaces_mul
#check @New.Data.span_short_integralRamified_eq_top
#check @New.Data.enough_forms
#check @New.Data.indexLe_normalizedPoincare
#check @New.Data.integral_forms_long

/- AegisDensityV1 -/
#check @AegisOmega.Discrete.Lift.two_scales

/- AegisWindowPriceV1 -/
#print AegisOmega.Discrete.Lift.PricedData
#check @AegisOmega.Discrete.Lift.price_at_fixed_scale

/- AegisChordV1 -/
#check @AegisOmega.Discrete.Lift.signed_chord
#check @AegisOmega.Discrete.Lift.signed_between

/- AegisRealV1 -/
#check @AegisOmega.Discrete.Lift.continuous_of_fourth
#check @AegisOmega.Discrete.Lift.continuous_of_integer

/- AegisScaleV1 -/
#print AegisOmega.Discrete.Lift.factor
#print AegisOmega.Discrete.Lift.budget
#check @AegisOmega.Discrete.Lift.factor_min
#check @AegisOmega.Discrete.Lift.budget_top
#check @AegisOmega.Discrete.Lift.budget_small
#check @AegisOmega.Discrete.Lift.variable_scale
#check @AegisOmega.Discrete.Lift.budget_near_minimum

/- AegisWidePrimesV1 -/
#check @AegisOmega.Discrete.Lift.wide_logDeriv
#check @AegisOmega.Discrete.Lift.wide_primes

/- AegisUniformTailV1 -/
#check @AegisOmega.Discrete.Lift.uniform_tail

/- AegisExplicitLossV1 -/
#print AegisOmega.Discrete.Lift.exponentAt
#print AegisOmega.Discrete.Lift.premium
#check @AegisOmega.Discrete.Lift.rate
#check @AegisOmega.Discrete.Lift.premium_subpower
#check @AegisOmega.Discrete.Lift.secondary_exponent
#print AegisOmega.Discrete.Lift.fixedCost
#check @AegisOmega.Discrete.Lift.discrete_quote
#check @AegisOmega.Discrete.Lift.quote_real

/- AegisScaleDataV1 -/
#check @AegisOmega.Discrete.Lift.variable_data
#check @AegisOmega.Discrete.Lift.variable_secondary
#check @AegisOmega.Discrete.Lift.variable_integer

/- AegisCharactersV1 -/
#check @AegisOmega.Discrete.Lift.zero_free_box
#print AegisOmega.Discrete.Lift.allCaps
#check @AegisOmega.Discrete.Lift.all_character_box
#check @AegisOmega.Discrete.Lift.strip_of_caps

/- AegisScalePriceV1 -/
#print AegisOmega.Discrete.Lift.arithmeticRate
#check @AegisOmega.Discrete.Lift.cap_of_rate
#check @AegisOmega.Discrete.Lift.caps_of_scale_cost


/- AegisDenseComparisonV1 -/
#check @AegisOmega.Discrete.Lift.fixed_scale_receipts
#check @AegisOmega.Discrete.Lift.subpower_integer
#check @AegisOmega.Discrete.Lift.subpower_real
#check @AegisOmega.Discrete.Lift.cap_at_every_level
#check @AegisOmega.Discrete.Lift.simultaneous_nonvanishing
#check @AegisOmega.dirichlet_strip

/- AegisPrimitiveV1 -/
#print AegisOmega.Primitive.trivialZeros
#check @AegisOmega.Primitive.generalized_riemann_hypothesis
