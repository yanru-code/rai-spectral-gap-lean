# Reading the statements

Paper numbering is for *Optimal Potts-Chain Redecompositions and a Convergence Rate for the Spectral-Gap Hierarchy of Rai et al.* C means d ≥ 2, finite one-site right canonical tensor, trace-one positive semidefinite stationary density, eventual word-map injectivity, nonzero 0 ≤ h ≤ I, zero two-site expectation, uniqueness among **all** two-sided FF states and strictly positive extended-real periodic gap liminf. No periodic uniqueness is assumed. Use the explicit signatures in the linked files for binder order and local lemma parameters. The table summarizes the application in this paper. Rows with C use the hypotheses of Theorem 1 after deriving the intermediate data.

Read [MainProperties](MPSMainBaselineClosure.lean) with the main entry. The first rate is against the infinite periodic limit. The comparison to a single ring for N ≥ m is one-sided. Endpoint and conservative truncations interlace. The MPS auxiliary projection is distinct from a projection off the whole physical open kernel.

P denotes propext, Cc denotes Classical.choice and Q denotes Quot.sound. FV refers to the checked Lean statement at the cited interface. The separate gamma result is an extension and is not a premise of Theorem 1.

|Paper|Result|Inputs in application|Conclusion and scope|Lean declaration and source|Status / axioms|
|---|---|---|---|---|---|
|1 · §2 / §14|Quantitative completeness|Canonical data C above|Four ordinary SDP limits, periodic limit, common threshold and rate, attainment, comparison and eventual kernel|[B22Continuation.MPSMainCommonThreshold.original_main_common_threshold](MPSMainCommonThreshold.lean)|FV · Cc,P,Q|
|1 · §2|Soundness|Nonzero positive interaction, m≥4 and N≥2m|Conservative optimum ≤ periodic gap|[B22Continuation.MPSConservativeSoundness.conservative_optimum_gap_bound](MPSConservativeSoundness.lean)|FV · Cc,P,Q|
|1 · §2|Order of indices|Canonical tensor and word coordinates|Matrix unit evaluated with reversed density indices|[B22Continuation.MPSManuscriptCoordinates.matrix_unit_order](MPSManuscriptCoordinates.lean)|FV · Cc,P,Q|
|1 · §6|Raw conservative face|C, m≥4|Conservative feasible values and suprema agree|[B22Continuation.MPSRawMPSLevelEquivalence.original_all_levels_equivalence](MPSRawMPSLevelEquivalence.lean)|FV · Cc,P,Q|
|1 · §6|Endpoint face|C, m≥4|Endpoint values agree with their MPS-face versions|[B22Continuation.MPSEndpointMPSQuotient.original_endpoint_values_equivalence](MPSEndpointMPSQuotient.lean)|FV · Cc,P,Q|
|1 · §6|Full matrix duality|C, conservative density|Full raw primal and dual objectives, feasible optimizer on certificate side|[B22Continuation.MPSRawStrongDuality.original_raw_strong_duality](MPSRawStrongDuality.lean)|FV · Cc,P,Q|
|1 · §7|Moments|Near-optimal witness from the raw SDP|Energy and complete second moment with the boundary correction|[B22Continuation.MPSRawSecondMomentBound.actual_near_optimal_second_moments](MPSRawSecondMomentBound.lean)|FV · Cc,P,Q|
|1 · §7|Cut penalty|Admissible buffered vector and positive denominator|Projection errors including crossing bonds|[B22Continuation.MPSActualRetainedProjection.actual_projection_moment_errors](MPSActualRetainedProjection.lean)|FV · Cc,P,Q|
|1 · §8|Endpoint channels|Canonical data with injective intervals and endpoint order|Common amplified limit on placed observables|[B22Continuation.MPSCommonLimitIdentification.common_limit_amplified](MPSCommonLimitIdentification.lean)|FV · Cc,P,Q|
|1 · §8|First and second moments|One positive pullback and compatible Gram bounds|Bound on the ratio for the same state|[B22Continuation.MPSOldNewMomentRatio.same_state_ratio](MPSOldNewMomentRatio.lean)|FV · Cc,P,Q|
|1 · §§9–12|Strict defect certificate|C|Eventually positive certificate, no uniform lower bound in the certificate length asserted|[B22Continuation.MPSCanonicalStrictBeta.model_eventual_strict_beta_certificate](MPSCanonicalStrictBeta.lean)|FV · Cc,P,Q|
|1 · §10|Central defect|All two-sided FF states coincide, admissible centred windows|Uniform vanishing in the open kernel|[B22Continuation.MPSUniformCentralDefect.central_Qs_uniform](MPSUniformCentralDefect.lean)|FV · Cc,P,Q|
|1 · §10|Fixed buffers|Normalized zero-witness sequence and fixed admissible buffers|Mass outside the two buffers tends to zero|[B22Continuation.MPSBufferWeightLimit.actual_two_buffer_weight_tendsto_zero](MPSBufferWeightLimit.lean)|FV · Cc,P,Q|
|1 · §12|Local variance|C, fixed local operator|Local quadratic inequality used by the original proof|[B22Continuation.MPSGNSQuadraticGap.gns_quadratic_form_gap](MPSGNSQuadraticGap.lean)|FV · Cc,P,Q|
|§12 extension|Prescribed gap|All-FF uniqueness, compatible spanning MPS data, 0 < gamma < periodic liminf|Local GNS quadratic inequality for this gamma|[RebuiltM.gns_quadratic_form_gap_at](PrescribedGamma.lean)|FV · Cc,P,Q|
|1 · §13|Physical comparison|C|Fixed positive comparison to canonical periodic parent|[B22Continuation.MPSPhysicalCanonicalComparison.manuscript_fixed_comparison](MPSPhysicalCanonicalComparison.lean)|FV · Cc,P,Q|
|1 · §13|Periodic kernel|C|Eventually the trace MPS spans the full ring kernel|[B22Continuation.MPSOriginalEventualUniqueness.original_eventual_uniqueness](MPSOriginalEventualUniqueness.lean)|FV · Cc,P,Q|
|1 · §13|Long buffers|Fixed short buffers in the coercive regime|Operator bound for long interval defect|[B22Continuation.MPSActualBoundaryDefectControl.model_boundary_operator_control](MPSActualBoundaryDefectControl.lean)|FV · Cc,P,Q|
|1 · §13|Linear cost|Full raw witness and fixed positive certificate|Bound linear in length|[B22Continuation.MPSLinearRawBuffer.linear_defect_from_fixed_certificate](MPSLinearRawBuffer.lean)|FV · Cc,P,Q|
|1 · §14|Geometric budget|C and compatible scales|Uniform converse estimate|[B22Continuation.MPSGeometricReverseBudget.original_geometric_reverse_budget](MPSGeometricReverseBudget.lean)|FV · Cc,P,Q|
|1 · §14|Bond rate|C at the bond index|Finite-volume upper error uniform for N≥n+1|[B22Continuation.MPSOriginalUniformBondRate.original_uniform_bond_rate](MPSOriginalUniformBondRate.lean)|FV · Cc,P,Q|
|1 · §14|Ordinary limits|C|Periodic and conservative ordinary convergence|[B22Continuation.MPSOriginalOrdinaryLimits.original_ordinary_limits](MPSOriginalOrdinaryLimits.lean)|FV · Cc,P,Q|
|1 · §14|Strict targets|C, target below limit|Eventually attainable certificates above target|[B22Continuation.MPSOriginalOrdinaryLimits.original_algorithm_completeness](MPSOriginalOrdinaryLimits.lean)|FV · Cc,P,Q|
|§15|Canonical representation|Positive-length injectivity and compatible representation data|Transfer from one injective block to main result|[B22Continuation.MPSPositiveBlockMain.main_from_one_positive_injective_block](MPSPositiveBlockMain.lean)|FV · Cc,P,Q|
|§15|Source version|Unscaled source, compatible eigenmatrices, norm one, every open window FF, closed-graph ground uniqueness, given positive periodic limit|Source specialization and conservative estimate|[B22Continuation.MPSUnscaledPublishedMain.unscaled_source_closed_graph_main](MPSUnscaledPublishedMain.lean)|FV · Cc,P,Q|
|§15|Graph criterion|Closed graph, resolvent data and dense local range|Abstract sufficiency only, no construction of physical dynamics|[B22Continuation.MPSResolventGraphCoreCriterion.graph_core_of_dense_resolvent_range](MPSResolventGraphCoreCriterion.lean)|FV · Cc,P,Q|
|2–3 · §3|Wall scalar tests|Scalar equalities and inequalities in the listed declarations|Only residual, pair ratio, three-colour cap and scalar minimum|[RebuiltPotts.primal_residual](PottsPolynomial.lean)|FV · Cc,P,Q|
|3 · §3|Pair value|Nonzero wall scale in scalar expression|Scalar identity|[RebuiltPotts.closest_pair_dual](PottsPolynomial.lean)|FV · Cc,P,Q|
|3 · §3|Packing|Scalar spacing inequalities|Three-colour bound only|[RebuiltPotts.tricolour_cap](PottsPolynomial.lean)|FV · Cc,P,Q|
|2 · §3|Cost|Scalar two-wall inequality|Scalar only|[RebuiltPotts.two_wall_minimum](PottsPolynomial.lean)|FV · Cc,P,Q|
|2–3|Potts and optimal fixed-range positive redecomposition|Positive w, fixed range, single translation cell|Exact values and the noncommuting cluster argument|Scalar parts only above|Analytic|
|4|Diagonal full-OBC|Zero cycle and positive edge|Finite-level graph value|No full Lean statement|Analytic|
|5|One-site counterexample|Specified nine diagonal costs|Restricted uniqueness is insufficient|No Lean statement|Analytic|
|§15|Infinite dynamics|Bounded nearest-neighbour interaction|Concrete group, generator and graph identification|Only abstract helper above|Analytic|
|Appendices A–B|Lifting, failures and examples|Hypotheses in each paragraph|Independent diagnostics|No blanket mechanization|Analytic and finite checks|

The conclusion does not cover general noncommuting full-OBC convergence, identification of the full GNS spectral infimum with the periodic limit, or a universal complexity bound. The elementary derivations and alternate choices of constants in the exposition are not claimed to be verbatim proof terms.
