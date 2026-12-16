import EC2
set_option pp.fullNames true
set_option format.width 120
set_option pp.maxSteps 1000000

/- Acceptance declarations and load-bearing bridges: actual types and transitive dependencies. -/
#check @EC2.Closed.arbitrary_partner_additivity
#print axioms EC2.Closed.arbitrary_partner_additivity
#check @EC2.Closed.balanced_block_entropy
#print axioms EC2.Closed.balanced_block_entropy
#check @EC2.Closed.balanced_cancellation
#print axioms EC2.Closed.balanced_cancellation
#check @EC2.Closed.balanced_endpoint
#print axioms EC2.Closed.balanced_endpoint
#check @EC2.Closed.bloch_decomposition
#print axioms EC2.Closed.bloch_decomposition
#check @EC2.Closed.block_derivative
#print axioms EC2.Closed.block_derivative
#check @EC2.Closed.block_hanner
#print axioms EC2.Closed.block_hanner
#check @EC2.Closed.canonical_concurrence
#print axioms EC2.Closed.canonical_concurrence
#check @EC2.Closed.canonical_form
#print axioms EC2.Closed.canonical_form
#check @EC2.Closed.canonical_on_face
#print axioms EC2.Closed.canonical_on_face
#check @EC2.Closed.compatible_phases
#print axioms EC2.Closed.compatible_phases
#check @EC2.Closed.density_iff
#print axioms EC2.Closed.density_iff
#check @EC2.Closed.entanglement_cost_finite
#print axioms EC2.Closed.entanglement_cost_finite
#check @EC2.Closed.entanglement_cost_formula
#print axioms EC2.Closed.entanglement_cost_formula
#check @EC2.Closed.entanglement_cost_real_formula
#print axioms EC2.Closed.entanglement_cost_real_formula
#check @EC2.Closed.finite_slice_reduction
#print axioms EC2.Closed.finite_slice_reduction
#check @EC2.Closed.fixedSlice_hull
#print axioms EC2.Closed.fixedSlice_hull
#check @EC2.Closed.fixed_axis_concurrence
#print axioms EC2.Closed.fixed_axis_concurrence
#check @EC2.Closed.formation_inf
#print axioms EC2.Closed.formation_inf
#check @EC2.Closed.formation_tensor_power
#print axioms EC2.Closed.formation_tensor_power
#check @EC2.Closed.gap_two
#print axioms EC2.Closed.gap_two
#check @EC2.Closed.general_block_entropy
#print axioms EC2.Closed.general_block_entropy
#check @EC2.Closed.hanner
#print axioms EC2.Closed.hanner
#check @EC2.Closed.log_norm_derivative
#print axioms EC2.Closed.log_norm_derivative
#check @EC2.Closed.measurement_chain
#print axioms EC2.Closed.measurement_chain
#check @EC2.Closed.operational_regularization
#print axioms EC2.Closed.operational_regularization
#check @EC2.Closed.orderedRoots_eq
#print axioms EC2.Closed.orderedRoots_eq
#check @EC2.Closed.padding
#print axioms EC2.Closed.padding
#check @EC2.Closed.pauli_y_pair
#print axioms EC2.Closed.pauli_y_pair
#check @EC2.Closed.phase_rows
#print axioms EC2.Closed.phase_rows
#check @EC2.Closed.physical_AB
#print axioms EC2.Closed.physical_AB
#check @EC2.Closed.physical_aux
#print axioms EC2.Closed.physical_aux
#check @EC2.Closed.physical_product
#print axioms EC2.Closed.physical_product
#check @EC2.Closed.positive_maximizer
#print axioms EC2.Closed.positive_maximizer
#check @EC2.Closed.positive_measurement
#print axioms EC2.Closed.positive_measurement
#check @EC2.Closed.pure_entropy
#print axioms EC2.Closed.pure_entropy
#check @EC2.Closed.real_state_concurrence
#print axioms EC2.Closed.real_state_concurrence
#check @EC2.Closed.real_state_root
#print axioms EC2.Closed.real_state_root
#check @EC2.Closed.regularized_limit
#print axioms EC2.Closed.regularized_limit
#check @EC2.Closed.roots_unique
#print axioms EC2.Closed.roots_unique
#check @EC2.Closed.signedSpin_mat
#print axioms EC2.Closed.signedSpin_mat
#check @EC2.Closed.signedSpin_real_symmetric
#print axioms EC2.Closed.signedSpin_real_symmetric
#check @EC2.Closed.signed_trace
#print axioms EC2.Closed.signed_trace
#check @EC2.Closed.spectral_readback
#print axioms EC2.Closed.spectral_readback
#check @EC2.Closed.split_balance
#print axioms EC2.Closed.split_balance
#check @EC2.Closed.split_entropy
#print axioms EC2.Closed.split_entropy
#check @EC2.Closed.strong_superadditivity
#print axioms EC2.Closed.strong_superadditivity
#check @EC2.Closed.tensorPowerStrong
#print axioms EC2.Closed.tensorPowerStrong
#check @EC2.Closed.transverse_max
#print axioms EC2.Closed.transverse_max
#check @EC2.Closed.transverse_z_exact
#print axioms EC2.Closed.transverse_z_exact
#check @EC2.Closed.von_neumann_bits
#print axioms EC2.Closed.von_neumann_bits
#check @EC2.Closed.wBits_strict
#print axioms EC2.Closed.wBits_strict
#check @EC2.Closed.zero_face_form
#print axioms EC2.Closed.zero_face_form
#check @EC2.Chord.hull_extreme
#print axioms EC2.Chord.hull_extreme
#check @EC2.complex_rectangular_hanner
#print axioms EC2.complex_rectangular_hanner
#check @EC2.wootters_spectral
#print axioms EC2.wootters_spectral
#check @EC2.wootters_formation
#print axioms EC2.wootters_formation
#check @EC2.ordered_wootters
#print axioms EC2.ordered_wootters
#check @EC2.optimal_common_concurrence
#print axioms EC2.optimal_common_concurrence
#check @EC2.fixed_axis_concurrence_closed
#print axioms EC2.fixed_axis_concurrence_closed
#check @EC2.continuous_formation_twoQubit
#print axioms EC2.continuous_formation_twoQubit
#check @EC2.concurrence_pure
#print axioms EC2.concurrence_pure
#check @EC2.concurrence_nonneg
#print axioms EC2.concurrence_nonneg
#check @EC2.concurrence_le_one
#print axioms EC2.concurrence_le_one
#check @EC2.zero_has_every_unit_axis
#print axioms EC2.zero_has_every_unit_axis
#check @EC2.transverseBound_attained
#print axioms EC2.transverseBound_attained
#check @EC2.gramState_matrix
#print axioms EC2.gramState_matrix
#check @EC2.weightedBlockEntropy_of_zero_weight
#print axioms EC2.weightedBlockEntropy_of_zero_weight
#check @EC2.normalize_gram_matrix
#print axioms EC2.normalize_gram_matrix
#check @EC2.Entropy.hasDerivWithinAt_abs_rpow_self_zero
#print axioms EC2.Entropy.hasDerivWithinAt_abs_rpow_self_zero
#check @EC2.Entropy.hasDerivWithinAt_hanner_entropy_rhs
#print axioms EC2.Entropy.hasDerivWithinAt_hanner_entropy_rhs
#check @EC2.Entropy.gramSpectrum_fromBlocks_neg
#print axioms EC2.Entropy.gramSpectrum_fromBlocks_neg
#check @EC2.Entropy.wBits_monotoneOn
#print axioms EC2.Entropy.wBits_monotoneOn
#check @EC2.pauli_expectation_left
#print axioms EC2.pauli_expectation_left
#check @EC2.pauli_expectation_right
#print axioms EC2.pauli_expectation_right
#check @EC2.pauli_expectation_joint
#print axioms EC2.pauli_expectation_joint
#check @EC2.rank_two_fixed_axis_concurrence
#print axioms EC2.rank_two_fixed_axis_concurrence
#check @EC2.ConcurrenceAlgebra.canonical_spin_flip
#print axioms EC2.ConcurrenceAlgebra.canonical_spin_flip
#check @EC2.ConcurrenceReduction.extreme_fixedSlice_rank_or_zero
#print axioms EC2.ConcurrenceReduction.extreme_fixedSlice_rank_or_zero
#check @EC2.ConcurrenceZeroFace.concurrence_zero_of_diagonal_marginals_antidiagonal
#print axioms EC2.ConcurrenceZeroFace.concurrence_zero_of_diagonal_marginals_antidiagonal
#check @EC2.blockEnsemble_mix
#print axioms EC2.blockEnsemble_mix
#check @EC2.blockEnsemble_cost
#print axioms EC2.blockEnsemble_cost
#check @EC2.formationBits_auxiliary_le_blocks
#print axioms EC2.formationBits_auxiliary_le_blocks
#check @EC2.strong_superadditivity_of_pure_entropy
#print axioms EC2.strong_superadditivity_of_pure_entropy
#check @EC2.Hanner.supporting_form
#print axioms EC2.Hanner.supporting_form
#check @EC2.Hanner.plane_projection
#print axioms EC2.Hanner.plane_projection
#check @EC2.Hanner.moment_fst
#print axioms EC2.Hanner.moment_fst
#check @EC2.Hanner.regular_hanner
#print axioms EC2.Hanner.regular_hanner
#check @EC2.Hanner.perturb_regular
#print axioms EC2.Hanner.perturb_regular
#check @EC2.Hanner.hermitian_hanner
#print axioms EC2.Hanner.hermitian_hanner
#check @EC2.Hanner.dilation_stat
#print axioms EC2.Hanner.dilation_stat
#check @EC2.Wootters.takagi
#print axioms EC2.Wootters.takagi
#check @EC2.Wootters.hollow
#print axioms EC2.Wootters.hollow
#check @EC2.Wootters.polygon_phases
#print axioms EC2.Wootters.polygon_phases
#check @EC2.Wootters.spectral_le_concurrence
#print axioms EC2.Wootters.spectral_le_concurrence
#check @EC2.Wootters.root_spectrum
#print axioms EC2.Wootters.root_spectrum
#check @EC2.Wootters.formula_of_factor
#print axioms EC2.Wootters.formula_of_factor
#check @EC2.Wootters.common_ensemble
#print axioms EC2.Wootters.common_ensemble
#check @EC2.Wootters.entropy_pure
#print axioms EC2.Wootters.entropy_pure
#check @EC2.Wootters.mixed_lower
#print axioms EC2.Wootters.mixed_lower
#check @EC2.Operational.FiniteLOCC.preserves_posSemidef
#print axioms EC2.Operational.FiniteLOCC.preserves_posSemidef
#check @EC2.Operational.FiniteLOCC.preserves_trace
#print axioms EC2.Operational.FiniteLOCC.preserves_trace
#check @EC2.Operational.bell_mes
#print axioms EC2.Operational.bell_mes
#check @EC2.Operational.FiniteLOCC.bell_rank
#print axioms EC2.Operational.FiniteLOCC.bell_rank
#check @EC2.Operational.prepare_rank
#print axioms EC2.Operational.prepare_rank
#check @EC2.Operational.prepare_factored
#print axioms EC2.Operational.prepare_factored
#check @EC2.Operational.trDistance_AB
#print axioms EC2.Operational.trDistance_AB
#check @EC2.Operational.trDistance_aux
#print axioms EC2.Operational.trDistance_aux
#check @EC2.Operational.RankDecomp.formation
#print axioms EC2.Operational.RankDecomp.formation
#check @EC2.Operational.entropy_le_log_rank
#print axioms EC2.Operational.entropy_le_log_rank
#check @EC2.Operational.uniform_converse
#print axioms EC2.Operational.uniform_converse
#check @EC2.Operational.achievable_ge_formation
#print axioms EC2.Operational.achievable_ge_formation
#check @EC2.Operational.truncate
#print axioms EC2.Operational.truncate
#check @EC2.Operational.tensor_dispersion
#print axioms EC2.Operational.tensor_dispersion
#check @EC2.Operational.errorMass_variance
#print axioms EC2.Operational.errorMass_variance
#check @EC2.Operational.one_shot
#print axioms EC2.Operational.one_shot
#check @EC2.Operational.achievable_one
#print axioms EC2.Operational.achievable_one
#check @EC2.Operational.achievable_above
#print axioms EC2.Operational.achievable_above
#check @EC2.Operational.cost_le_formation
#print axioms EC2.Operational.cost_le_formation
#check @EC2.Operational.cost_ge_formation
#print axioms EC2.Operational.cost_ge_formation
#check @EC2.Operational.achievable_formation
#print axioms EC2.Operational.achievable_formation
#check @EC2.Operational.optimal_rate
#print axioms EC2.Operational.optimal_rate
#check @EC2.Operational.limitRate_iff
#print axioms EC2.Operational.limitRate_iff
#check @EC2.Operational.limitRate_least
#print axioms EC2.Operational.limitRate_least
#check @EC2.Operational.twoTolerance_direct
#print axioms EC2.Operational.twoTolerance_direct
#check @EC2.Operational.twoTolerance_converse
#print axioms EC2.Operational.twoTolerance_converse
#check @EC2.Operational.twoTolerance_least
#print axioms EC2.Operational.twoTolerance_least
#check @EC2.Error.lower
#print axioms EC2.Error.lower
#check @EC2.Error.upper
#print axioms EC2.Error.upper
#check @EC2.Error.error_equivalence
#print axioms EC2.Error.error_equivalence
#check @EC2.Error.hht25
#print axioms EC2.Error.hht25
#check @EC2.Error.hht_error_equivalence
#print axioms EC2.Error.hht_error_equivalence
