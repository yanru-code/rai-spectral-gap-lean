import Lean
import QFaceCoordinates
import MPSWordNesting
import QICLean.Algebra.Matrix.MatrixAux
import PSDTraceSupport
import QICLean.Analysis.Optimization.ConicProgram
import QFaceAlgebra
import MPSSourceBoundaryConvention
import MPSWordSpan
import QFaceFrobenius
import MPSKroneckerPositivity
import QFaceBoundaryBounds
import NormalizedConic
import MPSIntersection
import MPSMatrixFamilyRigidity
import QFaceHermitianCone
import MPSFiniteChoiAmplification
import MPSBoundaryTensor
import NormalizedCompact
import NormalizedIdentity
import QFaceIsometry
import MPSWordEndpointChoi
import MPSGroundProjection
import MPSCompactInvariantFixedPoint
import NormalizedSlater
import MPSRelativeChoiOrder
import MPSGroundProjectionTransport
import MPSLocalEmbedding
import MPSMarginals
import MPSProjectionSize
import FaceSlater
import MPSDoubleEndpointChoi
import MPSLocalParent
import MPSProjectedConsistency
import MPSInjectivityEquivalence
import FaceDualReturn
import MPSCanonicalKernel
import MPSPositiveBlockInjectivity
import FiniteFaceCertificate
import MPSRawFiniteSlater
import MPSCanonicalLowerBound
import MPSFaithfulDensity
import FiniteFaceBeta
import MPSCanonicalDensity
import MPSOpenAtLength
import MPSPhysicalEndpointMaps
import MPSBetaOptimization
import MPSFixedPointFaithfulness
import MPSPhysicalBeta
import MPSBetaStrongDual
import MPSCanonicalState
import MPSNormalizedBeta
import MPSSimilarityGauge
import MPSRawBounds
import MPSGaugeNormalization
import MPSManuscriptCoordinates
import MPSUnitaryGauge
import MPSManuscriptBeta
import MPSStationaryExists
import MPSDefectTransport
import MPSForwardEigenFaithfulness
import MPSLocalFunctionalIdentification
import MPSPerronNonvanishing
import MPSPaddingTransport
import MPSCanonicalWitness
import MPSFixedBufferBound
import MPSCutProjectionAlgebra
import MPSNormalizedBuffer
import MPSCutMomentBounds
import MPSRightBufferBound
import MPSBufferGroundSupport
import MPSBufferProjectionAlgebra
import MPSZeroWitnessLocalFF
import MPSTensorBlockPlacement
import MPSDisjointPadding
import MPSActualBufferGeometry
import MPSPhysicalCutDecomposition
import MPSPhysicalWindowLocalization
import MPSPhysicalBufferAnnihilation
import MPSAuxiliaryShiftPropagation
import MPSPhysicalCoreCommutation
import MPSActualCutMoments
import MPSFiniteStateExtension
import MPSCenteredDensityCompactness
import MPSCenteredMarginalChannels
import MPSCompatibleFiniteTower
import MPSOBCDensityFamily
import MPSOBCMarginalFF
import MPSParityCenteredOBC
import MPSActualOBCCompactLimit
import MPSRawZeroStateALimit
import MPSLocalStateFunctionals
import MPSLocalStateOperatorBound
import MPSLocalExcitationPreparation
import MPSLocalStarAlgebraEmbedding
import MPSWeightedOrthogonality
import MPSPurificationNorms
import MPSWordCPMinorization
import MPSLocalAlgebraicLimit
import MPSWordChannelIterates
import MPSQuasilocalCompletion
import MPSCPPowerTrace
import MPSCPResidualIdentity
import MPSQuasilocalState
import MPSRelativeGramResidual
import MPSQuasilocalFFUniqueness
import MPSActualWordGramMixing
import MPSActualOBCLocalConvergence
import MPSPairedChannelOrder
import MPSCenteredBlockPlacement
import MPSUniformOBCObservable
import MPSActualEndpointMixing
import MPSCanonicalQuasilocalState
import MPSCanonicalWhitening
import MPSActualGNSRepresentation
import MPSCentralDefectConvergence
import MPSRepresentationData
import MPSWhiteningPullback
import MPSGroundNullExpectation
import MPSRawScaleLimits
import Gametheory.Scarf
import MPSScalarTensorGeometry
import MPSSourceConjugation
import MPSWhitenedGroundProjection
import MPSBufferWeightLimit
import Gametheory.Brouwer
import MPSSourceSpectralNormalization
import MPSTwoBufferWhitening
import MPSUniformCentralDefect
import Gametheory.Brouwer_product
import MPSPhysicalFilteredPullback
import B22BrouwerProduct
import MPSWhiteningTensorFormula
import B22CompactConvexFixedPoint
import MPSAuxiliaryBlockRigidity
import MPSPhysicalConcatenation
import MPSPhysicalEndpointCompression
import MPSPositiveEigenvector
import MPSAuxiliaryPaddingDescent
import MPSLimitChannelForms
import MPSPhysicalGNSPreparation
import MPSRawBufferReparametrization
import MPSForwardPerronExists
import MPSWhitenedLimitForms
import MPSPhysicalGNSOverlap
import MPSBareCanonicalWitness
import MPSCommonLimitIdentification
import MPSPeriodicPhysicalOperator
import MPSBareTensorState
import MPSActualOuterTrace
import MPSFullKernelSpectralGap
import MPSPeriodicMPSZeroState
import MPSPeriodicWindowGeometry
import MPSRawWitnessWhitening
import MPSTwoBufferMetricControl
import MPSTwoBufferPhysicalCompression
import MPSPositiveSpectralGap
import MPSPeriodicGroundExistence
import MPSPeriodicOBCRestriction
import MPSRawWitnessTauBounds
import MPSArbitraryCoreCPCompression
import MPSPeriodicLiminfGap
import MPSKernelCompressionBound
import MPSPeriodicSeamLocality
import MPSPhysicalCoreWindow
import MPSOriginalPeriodicGap
import MPSFullPeriodicKernelCompression
import MPSDisjointPhysicalWindows
import MPSPeriodicEnergySeam
import MPSActualInterfaceCompression
import MPSComplexKernelCompression
import MPSFullHamiltonianCPCompression
import MPSOddPeriodicPlacement
import MPSPeriodicGroundStateLimits
import MPSCommonLimitEnergyOrder
import MPSLocalEnergyCommutator
import MPSFiniteFFStateExistence
import MPSPeriodicExcitationEnergyGap
import MPSPeriodicExcitationProjection
import MPSEndpointEmission
import MPSRawTauEnergyUpper
import MPSGlobalBondIdentification
import MPSPhysicalLocalEnergy
import MPSFiniteLocalVariance
import MPSCoreEmissionEnergy
import MPSLocalGroundCriterion
import MPSSourceMatrixUnitFormula
import MPSGNSQuadraticGap
import MPSGroundUniquenessTransfer
import MPSPhysicalDerivationPlacement
import MPSResolventGraphCoreCriterion
import MPSPreparedGNSGap
import MPSCoreInterfaceEnergyLocalization
import MPSEmittedCoefficient
import MPSGNSCoreEnergy
import MPSPreparedEnergyEquivalence
import MPSMixedPreparedEnergy
import MPSActualGNSEnergyBounds
import MPSFixedBufferPositiveWeight
import MPSNoUnboundedRawZero
import MPSCanonicalStrictBeta
import MPSManuscriptStrictBeta
import MPSPeriodicCertificatePlacement
import MPSPeriodicBlockRotation
import MPSPeriodicCoboundary
import MPSPeriodicTranslationCounts
import MPSPhysicalCanonicalComparison
import MPSPeriodicPolynomialGeometry
import MPSPeriodicCorrelationCounting
import MPSConservativePeriodicSDP
import MPSConservativeSoundness
import MPSPeriodicKernelComparison
import MPSCanonicalPeriodicSupport
import MPSConservativeThermodynamicLower
import MPSPeriodicBoundaryRigidity
import MPSRawPrimalPositivity
import MPSOriginalEventualUniqueness
import MPSRawWeightedBoundary
import MPSRawExplicitFeasibility
import MPSRawSDPLinearCoordinates
import MPSRawStrongDuality
import MPSRawNearOptimalFace
import MPSPeriodicPositiveEnergyRatio
import MPSRawMomentTransport
import MPSRawPairPlacement
import MPSPairDistanceCounting
import MPSRawCorrelationMoments
import MPSSecondMomentScalar
import MPSRawSecondMomentBound
import MPSRawFixedCertificate
import MPSRetainedPenaltyScalar
import MPSRawBufferPenalty
import MPSPositiveEnergyComponent
import MPSRawBufferFaceTransport
import MPSModelBufferMoments
import MPSNestedPenaltyTrace
import MPSGeneralBufferEffectiveMoments
import MPSOldCompleteMoments
import MPSProjectionHilbertSchmidt
import MPSPositiveProjectionBounds
import MPSActualPenaltyDomination
import MPSActualRetainedProjection
import MPSActualProjectionCapDerived
import MPSFinitePlacedEndpoint
import MPSProjectedFirstMomentUpper
import MPSFiniteOutsidePhysical
import MPSBoundaryDefectTrace
import MPSFiniteCorePhysical
import MPSFiniteOutsideFF
import MPSFiniteTauCoordinates
import MPSPeriodicCoreCoordinates
import MPSPairedUpperOrder
import MPSPeriodicBlockBondSum
import MPSTruePeriodicDecomposition
import MPSTruePeriodicMoments
import MPSOldNewMomentRatio
import MPSActualPeriodicGluing
import MPSCorePositiveProbe
import MPSModelUniformRcalCap
import MPSBufferFilterPhysicalGluing
import MPSQuantifiedGramGluing
import MPSRawUniformReverseBound
import MPSLogarithmicGramTail
import MPSReverseErrorScales
import MPSUniformBracketLimits
import MPSLogarithmicBufferScales
import MPSQuantitativePenaltyBalance
import MPSRawAdditiveReverse
import MPSPenaltyScaleAdmissibility
import MPSOriginalOrdinaryLimits
import MPSUniformRateScalar
import MPSBufferedCoercivity
import MPSOriginalNumericalInputs
import MPSActualBoundaryDefectControl
import MPSLinearRawBuffer
import MPSModelLinearBuffer
import MPSGeometricReverseBudget
import MPSQuantitativeReverseBudget
import MPSOriginalBondRate
import MPSOriginalUniformBondRate
import MPSOriginalQuantitativeConvergence
import MPSOriginalUniformConvergence
import MPSRawAuxiliaryGroundConstraint
import MPSPointwiseAuxiliaryFace
import MPSRawMPSLevelEquivalence
import MPSEndpointHierarchy
import MPSEndpointInterlacing
import MPSEndpointMPSQuotient
import MPSHierarchyConvergenceTransfer
import MPSOriginalMainTheorem
import MPSMainBaselineClosure
import MPSMainCommonThreshold
import MPSRepresentationMain
import MPSIdentifiedSourceGap
import MPSPositiveBlockMain
import MPSSourceCanonicalState
import MPSUnitalMainNoDensity
import MPSPublishedSourceMain
import MPSUnscaledSourceState
import MPSBareSupportMain
import MPSUnscaledPublishedMain
import MPSAbstractStateMain
import MPSFaithfulPresentationStateBridge

open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 10000
run_cmd do
  let env ← getEnv
  let modules : Array String := #["QFaceCoordinates", "MPSWordNesting", "QICLean.Algebra.Matrix.MatrixAux", "PSDTraceSupport", "QICLean.Analysis.Optimization.ConicProgram", "QFaceAlgebra", "MPSSourceBoundaryConvention", "MPSWordSpan", "QFaceFrobenius", "MPSKroneckerPositivity", "QFaceBoundaryBounds", "NormalizedConic", "MPSIntersection", "MPSMatrixFamilyRigidity", "QFaceHermitianCone", "MPSFiniteChoiAmplification", "MPSBoundaryTensor", "NormalizedCompact", "NormalizedIdentity", "QFaceIsometry", "MPSWordEndpointChoi", "MPSGroundProjection", "MPSCompactInvariantFixedPoint", "NormalizedSlater", "MPSRelativeChoiOrder", "MPSGroundProjectionTransport", "MPSLocalEmbedding", "MPSMarginals", "MPSProjectionSize", "FaceSlater", "MPSDoubleEndpointChoi", "MPSLocalParent", "MPSProjectedConsistency", "MPSInjectivityEquivalence", "FaceDualReturn", "MPSCanonicalKernel", "MPSPositiveBlockInjectivity", "FiniteFaceCertificate", "MPSRawFiniteSlater", "MPSCanonicalLowerBound", "MPSFaithfulDensity", "FiniteFaceBeta", "MPSCanonicalDensity", "MPSOpenAtLength", "MPSPhysicalEndpointMaps", "MPSBetaOptimization", "MPSFixedPointFaithfulness", "MPSPhysicalBeta", "MPSBetaStrongDual", "MPSCanonicalState", "MPSNormalizedBeta", "MPSSimilarityGauge", "MPSRawBounds", "MPSGaugeNormalization", "MPSManuscriptCoordinates", "MPSUnitaryGauge", "MPSManuscriptBeta", "MPSStationaryExists", "MPSDefectTransport", "MPSForwardEigenFaithfulness", "MPSLocalFunctionalIdentification", "MPSPerronNonvanishing", "MPSPaddingTransport", "MPSCanonicalWitness", "MPSFixedBufferBound", "MPSCutProjectionAlgebra", "MPSNormalizedBuffer", "MPSCutMomentBounds", "MPSRightBufferBound", "MPSBufferGroundSupport", "MPSBufferProjectionAlgebra", "MPSZeroWitnessLocalFF", "MPSTensorBlockPlacement", "MPSDisjointPadding", "MPSActualBufferGeometry", "MPSPhysicalCutDecomposition", "MPSPhysicalWindowLocalization", "MPSPhysicalBufferAnnihilation", "MPSAuxiliaryShiftPropagation", "MPSPhysicalCoreCommutation", "MPSActualCutMoments", "MPSFiniteStateExtension", "MPSCenteredDensityCompactness", "MPSCenteredMarginalChannels", "MPSCompatibleFiniteTower", "MPSOBCDensityFamily", "MPSOBCMarginalFF", "MPSParityCenteredOBC", "MPSActualOBCCompactLimit", "MPSRawZeroStateALimit", "MPSLocalStateFunctionals", "MPSLocalStateOperatorBound", "MPSLocalExcitationPreparation", "MPSLocalStarAlgebraEmbedding", "MPSWeightedOrthogonality", "MPSPurificationNorms", "MPSWordCPMinorization", "MPSLocalAlgebraicLimit", "MPSWordChannelIterates", "MPSQuasilocalCompletion", "MPSCPPowerTrace", "MPSCPResidualIdentity", "MPSQuasilocalState", "MPSRelativeGramResidual", "MPSQuasilocalFFUniqueness", "MPSActualWordGramMixing", "MPSActualOBCLocalConvergence", "MPSPairedChannelOrder", "MPSCenteredBlockPlacement", "MPSUniformOBCObservable", "MPSActualEndpointMixing", "MPSCanonicalQuasilocalState", "MPSCanonicalWhitening", "MPSActualGNSRepresentation", "MPSCentralDefectConvergence", "MPSRepresentationData", "MPSWhiteningPullback", "MPSGroundNullExpectation", "MPSRawScaleLimits", "Gametheory.Scarf", "MPSScalarTensorGeometry", "MPSSourceConjugation", "MPSWhitenedGroundProjection", "MPSBufferWeightLimit", "Gametheory.Brouwer", "MPSSourceSpectralNormalization", "MPSTwoBufferWhitening", "MPSUniformCentralDefect", "Gametheory.Brouwer_product", "MPSPhysicalFilteredPullback", "B22BrouwerProduct", "MPSWhiteningTensorFormula", "B22CompactConvexFixedPoint", "MPSAuxiliaryBlockRigidity", "MPSPhysicalConcatenation", "MPSPhysicalEndpointCompression", "MPSPositiveEigenvector", "MPSAuxiliaryPaddingDescent", "MPSLimitChannelForms", "MPSPhysicalGNSPreparation", "MPSRawBufferReparametrization", "MPSForwardPerronExists", "MPSWhitenedLimitForms", "MPSPhysicalGNSOverlap", "MPSBareCanonicalWitness", "MPSCommonLimitIdentification", "MPSPeriodicPhysicalOperator", "MPSBareTensorState", "MPSActualOuterTrace", "MPSFullKernelSpectralGap", "MPSPeriodicMPSZeroState", "MPSPeriodicWindowGeometry", "MPSRawWitnessWhitening", "MPSTwoBufferMetricControl", "MPSTwoBufferPhysicalCompression", "MPSPositiveSpectralGap", "MPSPeriodicGroundExistence", "MPSPeriodicOBCRestriction", "MPSRawWitnessTauBounds", "MPSArbitraryCoreCPCompression", "MPSPeriodicLiminfGap", "MPSKernelCompressionBound", "MPSPeriodicSeamLocality", "MPSPhysicalCoreWindow", "MPSOriginalPeriodicGap", "MPSFullPeriodicKernelCompression", "MPSDisjointPhysicalWindows", "MPSPeriodicEnergySeam", "MPSActualInterfaceCompression", "MPSComplexKernelCompression", "MPSFullHamiltonianCPCompression", "MPSOddPeriodicPlacement", "MPSPeriodicGroundStateLimits", "MPSCommonLimitEnergyOrder", "MPSLocalEnergyCommutator", "MPSFiniteFFStateExistence", "MPSPeriodicExcitationEnergyGap", "MPSPeriodicExcitationProjection", "MPSEndpointEmission", "MPSRawTauEnergyUpper", "MPSGlobalBondIdentification", "MPSPhysicalLocalEnergy", "MPSFiniteLocalVariance", "MPSCoreEmissionEnergy", "MPSLocalGroundCriterion", "MPSSourceMatrixUnitFormula", "MPSGNSQuadraticGap", "MPSGroundUniquenessTransfer", "MPSPhysicalDerivationPlacement", "MPSResolventGraphCoreCriterion", "MPSPreparedGNSGap", "MPSCoreInterfaceEnergyLocalization", "MPSEmittedCoefficient", "MPSGNSCoreEnergy", "MPSPreparedEnergyEquivalence", "MPSMixedPreparedEnergy", "MPSActualGNSEnergyBounds", "MPSFixedBufferPositiveWeight", "MPSNoUnboundedRawZero", "MPSCanonicalStrictBeta", "MPSManuscriptStrictBeta", "MPSPeriodicCertificatePlacement", "MPSPeriodicBlockRotation", "MPSPeriodicCoboundary", "MPSPeriodicTranslationCounts", "MPSPhysicalCanonicalComparison", "MPSPeriodicPolynomialGeometry", "MPSPeriodicCorrelationCounting", "MPSConservativePeriodicSDP", "MPSConservativeSoundness", "MPSPeriodicKernelComparison", "MPSCanonicalPeriodicSupport", "MPSConservativeThermodynamicLower", "MPSPeriodicBoundaryRigidity", "MPSRawPrimalPositivity", "MPSOriginalEventualUniqueness", "MPSRawWeightedBoundary", "MPSRawExplicitFeasibility", "MPSRawSDPLinearCoordinates", "MPSRawStrongDuality", "MPSRawNearOptimalFace", "MPSPeriodicPositiveEnergyRatio", "MPSRawMomentTransport", "MPSRawPairPlacement", "MPSPairDistanceCounting", "MPSRawCorrelationMoments", "MPSSecondMomentScalar", "MPSRawSecondMomentBound", "MPSRawFixedCertificate", "MPSRetainedPenaltyScalar", "MPSRawBufferPenalty", "MPSPositiveEnergyComponent", "MPSRawBufferFaceTransport", "MPSModelBufferMoments", "MPSNestedPenaltyTrace", "MPSGeneralBufferEffectiveMoments", "MPSOldCompleteMoments", "MPSProjectionHilbertSchmidt", "MPSPositiveProjectionBounds", "MPSActualPenaltyDomination", "MPSActualRetainedProjection", "MPSActualProjectionCapDerived", "MPSFinitePlacedEndpoint", "MPSProjectedFirstMomentUpper", "MPSFiniteOutsidePhysical", "MPSBoundaryDefectTrace", "MPSFiniteCorePhysical", "MPSFiniteOutsideFF", "MPSFiniteTauCoordinates", "MPSPeriodicCoreCoordinates", "MPSPairedUpperOrder", "MPSPeriodicBlockBondSum", "MPSTruePeriodicDecomposition", "MPSTruePeriodicMoments", "MPSOldNewMomentRatio", "MPSActualPeriodicGluing", "MPSCorePositiveProbe", "MPSModelUniformRcalCap", "MPSBufferFilterPhysicalGluing", "MPSQuantifiedGramGluing", "MPSRawUniformReverseBound", "MPSLogarithmicGramTail", "MPSReverseErrorScales", "MPSUniformBracketLimits", "MPSLogarithmicBufferScales", "MPSQuantitativePenaltyBalance", "MPSRawAdditiveReverse", "MPSPenaltyScaleAdmissibility", "MPSOriginalOrdinaryLimits", "MPSUniformRateScalar", "MPSBufferedCoercivity", "MPSOriginalNumericalInputs", "MPSActualBoundaryDefectControl", "MPSLinearRawBuffer", "MPSModelLinearBuffer", "MPSGeometricReverseBudget", "MPSQuantitativeReverseBudget", "MPSOriginalBondRate", "MPSOriginalUniformBondRate", "MPSOriginalQuantitativeConvergence", "MPSOriginalUniformConvergence", "MPSRawAuxiliaryGroundConstraint", "MPSPointwiseAuxiliaryFace", "MPSRawMPSLevelEquivalence", "MPSEndpointHierarchy", "MPSEndpointInterlacing", "MPSEndpointMPSQuotient", "MPSHierarchyConvergenceTransfer", "MPSOriginalMainTheorem", "MPSMainBaselineClosure", "MPSMainCommonThreshold", "MPSRepresentationMain", "MPSIdentifiedSourceGap", "MPSPositiveBlockMain", "MPSSourceCanonicalState", "MPSUnitalMainNoDensity", "MPSPublishedSourceMain", "MPSUnscaledSourceState", "MPSBareSupportMain", "MPSUnscaledPublishedMain", "MPSAbstractStateMain", "MPSFaithfulPresentationStateBridge"]
  let mut known : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    if modules.contains env.header.moduleNames[i]!.toString then
      for c in env.header.moduleData[i]!.constants do
        known := known.insert c.name
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!.toString
    if modules.contains m then
      for c in env.header.moduleData[i]!.constants do
        if env.getModuleIdxFor? c.name != some i then
          IO.println ("DUP " ++ m ++ " " ++ c.name.toString)
          continue
        let mut xs : Array String := #[]
        for u in c.getUsedConstantsAsSet do
          if known.contains u then xs := xs.push u.toString
        let k := match c with
          | .axiomInfo _ => "axiom"
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | _ => "other"
        IO.println ("EDGE " ++ (toJson (#[m,c.name.toString,k,toString c.isUnsafe] ++ xs)).compress)
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for n in known do todo := todo.push n
  let mut cnt := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    cnt := cnt+1
    match env.find? n with
    | none => IO.println ("MISSING " ++ n.toString)
    | some c =>
      if c.isUnsafe then IO.println ("UNSAFE " ++ n.toString)
      match c with
      | .axiomInfo _ => IO.println ("AXIOM " ++ n.toString)
      | _ => pure ()
      for u in c.getUsedConstantsAsSet do
        if !seen.contains u then todo := todo.push u
  IO.println ("VISITED " ++ toString cnt)
