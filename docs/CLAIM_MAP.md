# From the paper to Lean

[Paper](../manuscript/EC2_PROOF.pdf) · [Proof guide](PROOF_GUIDE.md) · [Theorem statements](ROOT_READBACK.md) · [All declarations](DECLARATIONS.tsv)

Each entry links to the TeX source and to the Lean declarations that establish the result. Some equations combine several identities. The [expanded statements](../scripts/PhysicalContracts.lean) spell out the subsystems, units and rate convention used in the main theorem.

The introduction places the results in the context of prior work. The formal argument starts with the finite-dimensional definitions in Section 2.

## Definitions and main theorem

**[States and entropy](../manuscript/EC2_PROOF.tex#L74-L80)**  Density matrices are positive semidefinite with trace one. Entanglement of formation is the infimum of average marginal entropy in bits over all finite pure ensembles.

[`EC2.Closed.density_iff`](../EC2/Semantics.lean#L19) · [`EC2.Closed.von_neumann_bits`](../EC2/Semantics.lean#L30) · [`EC2.Closed.formation_inf`](../EC2/Semantics.lean#L34)

**[Subsystems](../manuscript/EC2_PROOF.tex#L74-L80)**  Regrouping the factors gives the two partial traces and the product across AA′ and BB′ in matrix entries.

[`EC2.Closed.physical_AB`](../EC2/Semantics.lean#L51) · [`EC2.Closed.physical_aux`](../EC2/Semantics.lean#L55) · [`EC2.Closed.physical_product`](../EC2/Semantics.lean#L59)

**[The function W](../manuscript/EC2_PROOF.tex#L82-L86)**  W is strictly increasing on [0,1] with endpoint values 0 and 1.

[`EC2.Entropy.wBits_zero`](../EC2/EntropyScalar.lean#L151) · [`EC2.Entropy.wBits_one`](../EC2/EntropyScalar.lean#L152) · [`EC2.Closed.wBits_strict`](../EC2/Semantics.lean#L77)

**[Wootters' formulas](../manuscript/EC2_PROOF.tex#L88-L97)**  Pure-state concurrence is twice the modulus of the determinant of the coefficient matrix. The ordered spin-flip roots include multiplicities. The convex roofs give the spectral formula for concurrence and the formula for formation.

[`EC2.Closed.pauli_y_pair`](../EC2/Semantics.lean#L64) · [`EC2.concurrence_pure`](../EC2/ConcurrenceQuantum.lean#L52) · [`EC2.ordered_wootters`](../EC2/WOrdered.lean#L26) · [`EC2.Closed.orderedRoots_eq`](../EC2/SpectralReadback.lean#L19) · [`EC2.Closed.roots_unique`](../EC2/SpectralReadback.lean#L39) · [`EC2.Closed.spectral_readback`](../EC2/SpectralReadback.lean#L50) · [`EC2.wootters_spectral`](../EC2/Wootters.lean#L13) · [`EC2.wootters_formation`](../EC2/Wootters.lean#L37)

**[(1)](../manuscript/EC2_PROOF.tex#L99-L103)**  Strong superadditivity holds for every state on AA′BB′. A and B are qubits. The finite dimensions of A′ and B′ are arbitrary and independent.

[`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69)

**[(2)](../manuscript/EC2_PROOF.tex#L105-L109)**  Entanglement of formation is additive for a two-qubit state tensored with any finite-dimensional bipartite state.

[`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74)

**[(3)](../manuscript/EC2_PROOF.tex#L111-L115)**  For every positive integer n, the entanglement of formation of n copies equals n times W of the one-copy concurrence.

[`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83)

**[(4)](../manuscript/EC2_PROOF.tex#L117-L123)**  The infimum of achievable Bell-pair rates equals W of concurrence. Finiteness and the real-valued identity follow separately.

[`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11) · [`EC2.Closed.entanglement_cost_finite`](../EC2/Closed.lean#L15) · [`EC2.Closed.entanglement_cost_real_formula`](../EC2/Closed.lean#L19)

## Block entropy

**[(5) · Lemma 1](../manuscript/EC2_PROOF.tex#L129-L142)**  The squared Frobenius norm is one. The four block weights are x/2, y/2, y/2, x/2 in row order. Zero-weight blocks contribute zero.

[`EC2.Closed.balanced_block_entropy`](../EC2/ClosedCore.lean#L23) · [`EC2.weightedBlockEntropy_of_zero_weight`](../EC2/Quantum.lean#L101)

**[(6)](../manuscript/EC2_PROOF.tex#L146-L156)**  Complex matrices of the same rectangular size and every real q ≥ 2. Zero padding preserves the norm. The proof of the inequality uses a Hermitian dilation.

[`EC2.Closed.hanner`](../EC2/BlockExact.lean#L14) · [`EC2.complex_rectangular_hanner`](../EC2/HRect.lean#L93) · [`EC2.Closed.padding`](../EC2/BlockExact.lean#L20)

**[(7)](../manuscript/EC2_PROOF.tex#L158-L170)**  Changing the signs of both off-diagonal blocks preserves the Gram spectrum. The sum of squares gives equality at q = 2.

[`EC2.Entropy.gramSpectrum_fromBlocks_neg`](../EC2/EntropyMatrixAlgebra.lean#L85) · [`EC2.Closed.block_hanner`](../EC2/BlockExact.lean#L35) · [`EC2.Entropy.spectralNorm_two_sq`](../EC2/EntropySpectral.lean#L30)

**[Endpoints of (5)](../manuscript/EC2_PROOF.tex#L171-L173)**  If either diagonal or off-diagonal mass vanishes, the direct sum gives equality.

[`EC2.Closed.balanced_endpoint`](../EC2/BlockExact.lean#L113)

**[(8)](../manuscript/EC2_PROOF.tex#L175-L182)**  The derivative of the log Schatten norm at 2 for a nonzero matrix is minus one quarter of the normalized Gram entropy in nats.

[`EC2.Closed.log_norm_derivative`](../EC2/BlockExact.lean#L48) · [`EC2.normalize_gram_matrix`](../EC2/QuantumEntropy.lean#L54) · [`EC2.normalized_block_entropy`](../EC2/QuantumEntropy.lean#L84)

**[(9)](../manuscript/EC2_PROOF.tex#L184-L196)**  The right derivative includes the case of equal norms. The absolute-difference term then has derivative zero.

[`EC2.Entropy.hasDerivAt_spectralNorm_two`](../EC2/EntropySpectral.lean#L35) · [`EC2.Entropy.hasDerivWithinAt_abs_rpow_self_zero`](../EC2/EntropyHanner.lean#L21) · [`EC2.Entropy.hanner_logarithmic_identity`](../EC2/EntropyScalar.lean#L189) · [`EC2.Closed.block_derivative`](../EC2/BlockExact.lean#L64)

**[(10)](../manuscript/EC2_PROOF.tex#L198-L202)**  The bound follows by comparing right derivatives at equality in (7). The two parts have total squared norm one.

[`EC2.Closed.split_entropy`](../EC2/BlockExact.lean#L76) · [`EC2.Entropy.right_derivative_le_of_le`](../EC2/EntropyScalar.lean#L256)

**[(11)](../manuscript/EC2_PROOF.tex#L204-L211)**  The direct-sum identity includes zero masses. Dividing the weighted Gram entropy by ln 2 converts nats to bits.

[`EC2.Closed.split_balance`](../EC2/BlockExact.lean#L90) · [`EC2.weightedBlockEntropy_eq_weightedGramEntropy`](../EC2/BlockEntropy.lean#L20)

**[(12)](../manuscript/EC2_PROOF.tex#L213-L224)**  For arbitrary normalized block weights the correction is the four-outcome entropy minus the binary entropy of the diagonal mass minus one bit. It vanishes under balance.

[`EC2.Closed.general_block_entropy`](../EC2/ClosedCore.lean#L38) · [`EC2.Closed.balanced_cancellation`](../EC2/Semantics.lean#L90)

## Concurrence at fixed marginal axes

**[Bloch coordinates](../manuscript/EC2_PROOF.tex#L229-L238)**  Local and joint Pauli expectations reconstruct the state. The unit-vector condition agrees with the Euclidean norm.

[`EC2.Closed.bloch_decomposition`](../EC2/BlochReadback.lean#L92) · [`EC2.pauli_expectation_left`](../EC2/ConcurrenceExpectations.lean#L14) · [`EC2.pauli_expectation_right`](../EC2/ConcurrenceExpectations.lean#L24) · [`EC2.pauli_expectation_joint`](../EC2/ConcurrenceExpectations.lean#L34) · [`EC2.ConcurrenceGeometry.sqLength_eq_one_iff_norm`](../EC2/ConcurrenceGeometry.lean#L40)

**[(13) · Lemma 2](../manuscript/EC2_PROOF.tex#L229-L246)**  The bound holds for every admissible pair of unit axes. At a zero marginal Bloch vector any unit axis is admissible. The transverse maximum is attained.

[`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49) · [`EC2.Closed.transverse_max`](../EC2/Semantics.lean#L72) · [`EC2.zero_has_every_unit_axis`](../EC2/ConcurrenceQuantum.lean#L122)

**[Product kernel](../manuscript/EC2_PROOF.tex#L248-L252)**  A complex subspace of dimension at least two contains a nonzero product vector. Local unitaries take a kernel vector to the computational basis vector 01.

[`EC2.subspace_contains_product`](../EC2/ConcurrenceKernel.lean#L19) · [`EC2.rank_le_two_product_kernel`](../EC2/ConcurrenceKernel.lean#L48) · [`EC2.rank_le_two_exists_local_kernel_face`](../EC2/ConcurrenceKernelTransport.lean#L90)

**[(14)](../manuscript/EC2_PROOF.tex#L254-L261)**  A two-column Gram factor, a column rotation and phase choices give the canonical form with L, s, t and r nonnegative, allowing zero entries.

[`EC2.ConcurrenceReduction.exists_rank_le_factor`](../EC2/ConcurrenceFactor.lean#L47) · [`EC2.exists_qubit_row_alignment`](../EC2/ConcurrenceAlignment.lean#L30) · [`EC2.Closed.compatible_phases`](../EC2/CanonicalForm.lean#L14) · [`EC2.Closed.canonical_form`](../EC2/CanonicalForm.lean#L98)

**[(15)](../manuscript/EC2_PROOF.tex#L263-L274)**  The spin-flip matrix of the factor has singular-value gap 2Lt. Dividing by the trace N of the unnormalized state gives the exact concurrence. The rank-two bound also follows from the column ensemble alone.

[`EC2.ConcurrenceBloch.canonicalDensity_trace`](../EC2/ConcurrenceBloch.lean#L51) · [`EC2.ConcurrenceAlgebra.canonical_spin_flip`](../EC2/ConcurrenceAlgebra.lean#L49) · [`EC2.Closed.gap_two`](../EC2/CanonicalExact.lean#L14) · [`EC2.Closed.canonical_concurrence`](../EC2/CanonicalExact.lean#L40)

**[(16)](../manuscript/EC2_PROOF.tex#L276-L281)**  The two unnormalized Bloch vectors are computed by Pauli traces.

[`EC2.ConcurrenceBloch.canonicalDensity_blochA`](../EC2/ConcurrenceBloch.lean#L59) · [`EC2.ConcurrenceBloch.canonicalDensity_blochB`](../EC2/ConcurrenceBloch.lean#L69)

**[(17)](../manuscript/EC2_PROOF.tex#L283-L293)**  The correlation matrix acts by the diagonal map D plus two rank-one corrections.

[`EC2.ConcurrenceBloch.canonicalDensity_correlation`](../EC2/ConcurrenceBloch.lean#L79) · [`EC2.ConcurrenceBloch.canonical_correlation_action`](../EC2/ConcurrenceBloch.lean#L94)

**[(18)](../manuscript/EC2_PROOF.tex#L295-L299)**  Orthogonality to the prescribed axes removes both corrections, including when a marginal Bloch vector vanishes.

[`EC2.ConcurrenceGeometry.corrections_vanish`](../EC2/ConcurrenceGeometry.lean#L238) · [`EC2.ConcurrenceGeometry.transverse_parallel`](../EC2/ConcurrenceGeometry.lean#L250)

**[(19)](../manuscript/EC2_PROOF.tex#L301-L312)**  For positive c, a common perpendicular and the lower stretch bound for D give the two transverse vectors. The rank-at-most-two theorem includes c = 0 and transports the axes back.

[`EC2.ConcurrenceGeometry.common_perpendicular`](../EC2/ConcurrenceGeometry.lean#L90) · [`EC2.ConcurrenceGeometry.diagAction_sqLength_lower`](../EC2/ConcurrenceGeometry.lean#L177) · [`EC2.ConcurrenceGeometry.fixed_axes_diagonal_lower`](../EC2/ConcurrenceGeometry.lean#L197) · [`EC2.ConcurrenceBloch.canonical_fixed_axes_correlation`](../EC2/ConcurrenceBloch.lean#L106) · [`EC2.rank_two_fixed_axis_concurrence`](../EC2/ConcurrenceRankTwo.lean#L20)

**[(20)](../manuscript/EC2_PROOF.tex#L316-L322)**  In the computational frame the maximum is twice the sum of the moduli of the two antidiagonal entries. Diagonal phases preserve the maximum and make both entries nonnegative.

[`EC2.Closed.transverse_z_exact`](../EC2/CanonicalExact.lean#L79) · [`EC2.exists_nonnegative_antidiagonal_gauge`](../EC2/ConcurrenceAntidiagonalPhase.lean#L80) · [`EC2.transverseBound_localConj_phase`](../EC2/ConcurrencePhaseAxes.lean#L25) · [`EC2.transverse_correlation_zAxis_gauge`](../EC2/ConcurrenceGauge.lean#L19)

**[Extreme points](../manuscript/EC2_PROOF.tex#L324-L326)**  The fixed slice is compact and convex. At rank q ≥ 3 the support has q² Hermitian parameters. Away from the zero face, at most eight homogeneous conditions leave room for a two-sided perturbation.

[`EC2.ConcurrenceReduction.convex_fixedSlice`](../EC2/ConcurrenceSlice.lean#L30) · [`EC2.ConcurrenceReduction.isCompact_fixedSlice`](../EC2/ConcurrenceSlice.lean#L39) · [`EC2.ConcurrenceReduction.finrank_hermitian`](../EC2/ConcurrenceReduction.lean#L39) · [`EC2.ConcurrenceReduction.exists_nonzero_hermitian_kernel_eight`](../EC2/ConcurrenceReduction.lean#L65) · [`EC2.ConcurrenceReduction.exists_feasible_supported_perturbation`](../EC2/ConcurrencePerturbation.lean#L104) · [`EC2.ConcurrenceReduction.extreme_fixedSlice_rank_or_zero`](../EC2/ConcurrenceSupport.lean#L111)

**[(21)](../manuscript/EC2_PROOF.tex#L328-L334)**  Diagonal marginals and two zero antidiagonal entries force the displayed matrix form.

[`EC2.Closed.zero_face_form`](../EC2/CanonicalForm.lean#L107)

**[(22)](../manuscript/EC2_PROOF.tex#L336-L343)**  For a real state the absolute eigenvalues of the signed spin matrix give the spin-flip roots and the trace bound. On the zero face the trace vanishes. A product ensemble also proves zero concurrence directly.

[`EC2.Closed.signedSpin_real_symmetric`](../EC2/SpectralReadback.lean#L72) · [`EC2.Closed.real_state_root`](../EC2/RealRoot.lean#L20) · [`EC2.Closed.real_state_concurrence`](../EC2/RealRoot.lean#L54) · [`EC2.ConcurrenceZeroFace.spin_trace_zero_of_antidiagonal`](../EC2/ConcurrenceZeroFace.lean#L137) · [`EC2.ConcurrenceZeroFace.exists_real_zero_determinant_factor`](../EC2/ConcurrenceZeroFace.lean#L104) · [`EC2.ConcurrenceZeroFace.concurrence_zero_of_diagonal_marginals_antidiagonal`](../EC2/ConcurrenceZeroFacePhase.lean#L29)

**[Finite mixtures](../manuscript/EC2_PROOF.tex#L345-L350)**  The finite extreme-point decomposition gives both inequalities after (22). The proof used in the all-rank theorem passes through the closed convex hull and continuity.

[`EC2.Chord.hull_extreme`](../EC2/ExtremeReadback.lean#L102) · [`EC2.Closed.fixedSlice_hull`](../EC2/ExtremeReadback.lean#L149) · [`EC2.Closed.finite_slice_reduction`](../EC2/ExtremeReadback.lean#L156) · [`EC2.ConcurrenceReduction.fixedSlice_bound_of_terminals`](../EC2/ConcurrenceSlice.lean#L124) · [`EC2.fixedSlice_rank_two_concurrence`](../EC2/ConcurrenceFull.lean#L47) · [`EC2.wootters_spectral`](../EC2/Wootters.lean#L13) · [`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49)

## From pure extensions to dilution cost

**[(23)](../manuscript/EC2_PROOF.tex#L355-L365)**  The sign of a maximizing direction can be chosen so that the correlation is nonnegative. The local bases give the four joint probabilities with uniform marginals.

[`EC2.Closed.positive_maximizer`](../EC2/MeasurementExact.lean#L10) · [`EC2.Closed.positive_measurement`](../EC2/MeasurementExact.lean#L22) · [`EC2.measurementProbability_balanced`](../EC2/MeasurementAlgebra.lean#L56)

**[(24)](../manuscript/EC2_PROOF.tex#L367-L374)**  One pair of bases and one coefficient matrix witness both entropy inequalities, for each prescribed pair of admissible axes.

[`EC2.Closed.measurement_chain`](../EC2/MeasurementExact.lean#L50)

**[(25)](../manuscript/EC2_PROOF.tex#L376-L385)**  The block ensemble has the auxiliary marginal as its mixture. Its average entanglement bounds the entanglement of formation of that marginal from above, giving the pure-state inequality.

[`EC2.blockEnsemble_mix`](../EC2/BlockEnsemble.lean#L28) · [`EC2.blockEnsemble_cost`](../EC2/BlockEnsemble.lean#L54) · [`EC2.formationBits_auxiliary_le_blocks`](../EC2/BlockPureClosure.lean#L28) · [`EC2.Closed.pure_entropy`](../EC2/ClosedCore.lean#L61)

**[Mixed states, (1)](../manuscript/EC2_PROOF.tex#L387-L394)**  Partial trace commutes with mixing. Apply convexity on each marginal and take the infimum over pure ensembles.

[`EC2.marginalAB_mix`](../EC2/Measurements.lean#L121) · [`EC2.marginalAux_mix`](../EC2/Measurements.lean#L126) · [`EC2.formationBits_finite_jensen`](../EC2/ConvexRoofFormation.lean#L41) · [`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69)

**[Products, (2)–(3)](../manuscript/EC2_PROOF.tex#L396-L398)**  Products of nearly optimal ensembles give subadditivity. Combine with (1) and iterate. The recursive tensor power with index n represents n + 1 copies.

[`EC2.exists_pure_ensemble_formationBits_lt`](../EC2/ConvexRoofFormation.lean#L65) · [`EC2.partnerEnsemble_mix`](../EC2/ConvexRoofProduct.lean#L62) · [`EC2.formationBits_partner_subadditivity`](../EC2/ConvexRoofProduct.lean#L116) · [`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74) · [`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83)

**[Cost, (4)](../manuscript/EC2_PROOF.tex#L398-L404)**  The converse uses strong superadditivity. Explicit protocols attain rates above formation up to one, and rate one is exact. The cost and the tensor-power limit agree for every two-qubit state.

[`EC2.Operational.uniform_converse`](../EC2/AConverse.lean#L39) · [`EC2.Operational.achievable_above`](../EC2/ADirect.lean#L68) · [`EC2.Operational.achievable_one`](../EC2/ADirect.lean#L35) · [`EC2.Closed.regularized_limit`](../EC2/ClosedCore.lean#L87) · [`EC2.Closed.operational_regularization`](../EC2/Closed.lean#L7) · [`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11)

**[Error criteria](../manuscript/EC2_PROOF.tex#L404-L407)**  The root-fidelity bounds imply equivalence of vanishing trace distance and Bures error for varying dimensions, including the normalization of Hayden, Horodecki and Terhal.

[`EC2.Error.lower`](../EC2/FFuchs.lean#L57) · [`EC2.Error.upper`](../EC2/FBures.lean#L98) · [`EC2.Error.hht25`](../EC2/HHMetric.lean#L28) · [`EC2.Error.error_equivalence`](../EC2/FFuchs.lean#L71) · [`EC2.Error.hht_error_equivalence`](../EC2/HHMetric.lean#L47)

**Further results**  The optimum is attainable. Closing the reachable outputs in trace distance preserves the rates. The single-block criterion with separate rate and Bures tolerances gives the same minimum.

[`EC2.Operational.optimal_rate`](../EC2/Rate.lean#L66) · [`EC2.Operational.limitRate_iff`](../EC2/OperationalLimits.lean#L33) · [`EC2.Operational.limitRate_least`](../EC2/OperationalLimits.lean#L49) · [`EC2.Operational.twoTolerance_least`](../EC2/OperationalLimits.lean#L91)

## Theorems with explicit hypotheses

The declarations below take the indicated theorems as arguments. The corresponding results in `EC2.Closed` use proofs from this project. For (4) the paper applies regularization, while [the direct Lean proof](../EC2/ACost.lean) derives both cost and regularization from bounds on achievable rates.

- [`EC2.balanced_complex_rectangular_block_entropy`](../EC2/BlockEntropy.lean#L28) · Rectangular Hanner at the block dimensions.<br>
  [`EC2.Closed.balanced_block_entropy`](../EC2/ClosedCore.lean#L23) · [`EC2.complex_rectangular_hanner`](../EC2/HRect.lean#L93)
- [`EC2.fixed_axis_concurrence`](../EC2/ConcurrenceFull.lean#L82) · Wootters spectral formula.<br>
  [`EC2.Closed.fixed_axis_concurrence`](../EC2/ClosedCore.lean#L49) · [`EC2.wootters_spectral`](../EC2/Wootters.lean#L13)
- [`EC2.strong_superadditivity`](../EC2/Targets.lean#L25) · Rectangular Hanner at the doubled auxiliary dimensions and both Wootters formulas.<br>
  [`EC2.Closed.strong_superadditivity`](../EC2/ClosedCore.lean#L69) · [`EC2.wootters_formation`](../EC2/Wootters.lean#L37)
- [`EC2.arbitrary_partner_additivity`](../EC2/Targets.lean#L35) · Same hypotheses as for (1).<br>
  [`EC2.Closed.arbitrary_partner_additivity`](../EC2/ClosedCore.lean#L74)
- [`EC2.formation_tensor_power`](../EC2/Targets.lean#L55) · Rectangular Hanner in all finite dimensions and both Wootters formulas.<br>
  [`EC2.Closed.formation_tensor_power`](../EC2/ClosedCore.lean#L83)
- [`EC2.entanglement_cost_formula`](../EC2/Targets.lean#L66) · The hypotheses for (3) and two-qubit regularization.<br>
  [`EC2.Closed.entanglement_cost_formula`](../EC2/Closed.lean#L11) · [`EC2.Closed.operational_regularization`](../EC2/Closed.lean#L7)
