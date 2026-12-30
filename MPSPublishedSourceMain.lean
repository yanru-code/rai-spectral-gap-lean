import MPSSourceCanonicalState
import MPSSourceBoundaryConvention
import MPSGroundUniquenessTransfer
import MPSOriginalNumericalInputs

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSPublishedSourceMain
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSSourceCanonicalState B22Continuation.MPSSourceBoundaryConvention
open B22Continuation.MPSSourceMatrixUnitFormula B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSMainCommonThreshold
open B22Continuation.MPSRepresentationMain B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSGroundUniquenessTransfer B22Continuation.MPSLocalGroundCriterion
open B22Continuation.MPSOriginalNumericalInputs B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

theorem published_source_ff_main
    (hdim : 2≤Fintype.card σ) (omega : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hl : dualTransfer V L=L) (hr : (∑ i,V i*R*(V i)ᴴ)=R) (ht : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (sourceBoundary V k))
    (hwords : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      omega.functional (coreEmbedding n (Matrix.single w v 1))=
        (L*wordProduct V w*R*(wordProduct V v)ᴴ).trace)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : IsFF omega h) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    (hgap : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
      (hrho : rho.PosDef) (htr : rho.trace=1)
      (hu : (∑ i,A i*(A i)ᴴ)=1) (hf : dualTransfer A rho=rho),
      omega=canonicalState A rho hrho.posSemidef htr hf hu ∧ FullConclusion A h := by
  obtain ⟨A,rho,hrho,htr,hu,hf,hstate,hdens,hinjA⟩ := published_MPS_to_canonical
    omega V L R hL hR hl hr ht k hk (source_injectivity_to_boundary V k hinj) hwords
  have he := ff_core_bond_zero omega h hff
  rw [hstate,core_expectation] at he
  have hffM : manuscriptExpectation A 2 rho h=0 := by
    rw [all_local_expectations,Matrix.trace_mul_comm]
    exact he
  have huniq : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef htr hf hu :=
    fun q hq => (hunique q hq).trans hstate
  exact ⟨A,rho,hrho,htr,hu,hf,hstate,original_main_common_threshold
    hdim A rho hrho.posSemidef htr hu hf h hh hne hup hffM hinjA huniq hgap⟩

/-- This root uses the explicitly closed LOCAL derivation graph, not an
unproved replacement for the full dynamical generator domain. -/
theorem published_source_closedGraph_main
    (omega : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hl : dualTransfer V L=L) (hr : (∑ i,V i*R*(V i)ᴴ)=R) (ht : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (sourceBoundary V k))
    (hwords : ∀ n : ℕ,1≤n → ∀ w v : Word σ n,
      omega.functional (coreEmbedding n (Matrix.single w v 1))=
        (L*wordProduct V w*R*(wordProduct V v)ᴴ).trace)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hnorm : ‖h‖=1)
    (hfin : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0)
    (hunique : ∀ q : QuantumState σ,ClosedGraphGround q h → q=omega)
    (Delta : ℝ) (hDelta : 0<Delta) (hlim : Tendsto (periodicGap h) atTop (𝓝 Delta)) :
    ∃ A : σ → Matrix b b ℂ,FullConclusion A h := by
  obtain ⟨hne,hup⟩ := original_norm_one_contraction h hh hnorm
  have hdim := physical_dimension_from_finite_FF h hne hfin
  obtain ⟨hff,huff⟩ := unique_closed_graph_ground_implies_ff_unique omega h hh hfin hunique
  have hgap := positive_ordinary_gap_to_original_liminf h Delta hDelta hlim
  obtain ⟨A,rho,hrho,htr,hu,hf,hstate,hmain⟩ := published_source_ff_main hdim omega
    V L R hL hR hl hr ht k hk hinj hwords h hh hne hup hff huff hgap
  exact ⟨A,hmain⟩

set_option pp.fullNames true in
#print axioms published_source_ff_main
set_option pp.fullNames true in
#print axioms published_source_closedGraph_main
end B22Continuation.MPSPublishedSourceMain
