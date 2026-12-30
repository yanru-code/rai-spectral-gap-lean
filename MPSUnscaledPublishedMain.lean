import MPSUnscaledSourceState
import MPSPublishedSourceMain
import MPSIdentifiedSourceGap

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSUnscaledPublishedMain
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSMainCommonThreshold
open B22Continuation.MPSRepresentationMain B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSGroundUniquenessTransfer B22Continuation.MPSLocalGroundCriterion
open B22Continuation.MPSOriginalNumericalInputs B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSSourceBoundaryConvention B22Continuation.MPSSourceMatrixUnitFormula
open B22Continuation.MPSUnscaledSourceState B22Continuation.MPSIdentifiedSourceGap
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSRawAdditiveReverse
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

/-- Complete assembly for the stated closed-LOCAL-graph ground convention.
The missing identification with the external full dynamical generator is
NOT inserted as a hypothesis and is NOT claimed by this theorem. -/
theorem unscaled_source_closed_graph_main
    (omega : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (r : ℝ) (hr : 0<r) (hl : dualTransfer V L=r • L)
    (hRfix : (∑ i,V i*R*(V i)ᴴ)=r • R) (ht : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (sourceBoundary V k))
    (hwords : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      omega.functional (coreEmbedding n (Matrix.single w v 1))=
        ((r : ℂ)⁻¹)^n*(L*wordProduct V w*R*(wordProduct V v)ᴴ).trace)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hnorm : ‖h‖=1)
    (hfin : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0)
    (hunique : ∀ q : QuantumState σ,ClosedGraphGround q h → q=omega)
    (Delta : ℝ) (hDelta : 0<Delta) (hlim : Tendsto (periodicGap h) atTop (𝓝 Delta)) :
    ∃ A : σ → Matrix b b ℂ,FullConclusion A h ∧
      Tendsto (conservativeSequence h) atTop (𝓝 Delta) ∧
      ∃ C_h : ℝ,0<C_h ∧ ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∀ hm : 4≤m,
        0≤Delta-conservativeOptimum h m hm ∧
          Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ)) := by
  obtain ⟨hne,hup⟩ := original_norm_one_contraction h hh hnorm
  have hdim := physical_dimension_from_finite_FF h hne hfin
  obtain ⟨hff,huff⟩ := unique_closed_graph_ground_implies_ff_unique omega h hh hfin hunique
  have hgap := positive_ordinary_gap_to_original_liminf h Delta hDelta hlim
  obtain ⟨A,rho,hrho,htr,hu,hf,hstate,hinjA⟩ := unscaled_published_MPS_to_canonical
    omega V L R hL hR r hr hl hRfix ht k hk hinj hwords
  have he := ff_core_bond_zero omega h hff
  rw [hstate,core_expectation] at he
  have hffM : manuscriptExpectation A 2 rho h=0 := by
    rw [all_local_expectations,Matrix.trace_mul_comm]
    exact he
  have huniq : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef htr hf hu :=
    fun q hq => (huff q hq).trans hstate
  have hmain : FullConclusion A h := original_main_common_threshold
    hdim A rho hrho.posSemidef htr hu hf h hh hne hup hffM hinjA huniq hgap
  exact ⟨A,hmain,identified_periodic_limit_and_rate A h hmain Delta hlim⟩

set_option pp.proofs false in
#print unscaled_source_closed_graph_main
set_option pp.fullNames true in
#print axioms unscaled_source_closed_graph_main
end B22Continuation.MPSUnscaledPublishedMain
