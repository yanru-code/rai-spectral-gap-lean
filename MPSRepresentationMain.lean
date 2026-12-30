import MPSMainCommonThreshold
import MPSRepresentationData
import MPSGaugeNormalization
import MPSUnitaryGauge
import MPSStationaryExists

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace B22Continuation.MPSRepresentationMain
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSRawAdditiveReverse
open B22Continuation.MPSRawMPSLevelEquivalence B22Continuation.MPSEndpointHierarchy
open B22Continuation.MPSOriginalMainTheorem B22Continuation.MPSMainBaselineClosure
open B22Continuation.MPSMainCommonThreshold B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSSimilarityGauge B22Continuation.MPSGaugeNormalization
open B22Continuation.MPSUnitaryGauge
open B22Continuation.MPSEndpointMPSQuotient
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

/-- Literal complete conclusion of the existing main entry, including the
common rate threshold and ALL larger periodic volumes. No conclusion is dropped. -/
def FullConclusion (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) : Prop :=
    ∃ (s : ℕ) (hs : 2≤s) (Delta C_h : ℝ),MainProperties A h s hs Delta C_h ∧
      ∃ m0 : ℕ,4≤m0 ∧ ∀ m : ℕ,m0≤m → ∃ hm : 4≤m,
        (0≤Delta-conservativeOptimum h m hm ∧ Delta-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-endpointOptimum h m hm ∧ Delta-endpointOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-mpsConservativeOptimum A h m hm ∧ Delta-mpsConservativeOptimum A h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        (0≤Delta-sSup (mpsEndpointValues A h m hm) ∧ Delta-sSup (mpsEndpointValues A h m hm)≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))) ∧
        ∀ (N : ℕ) (hN : m≤N),periodicGap h N-conservativeOptimum h m hm≤C_h*Real.sqrt (Real.log (m : ℝ)/(m : ℝ))

/-- A representation-data bridge, NOT an existence theorem for Perron data.
Every physical h and hierarchy definition is unchanged. The displayed fixed
point data are the explicit scope; existence from a bare primitive tensor is
a separate obligation and is not hidden here. -/
theorem main_from_faithful_two_boundary_presentation
    (hdim : 2≤Fintype.card σ) (B : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hleft : dualTransfer B L=L) (hright : (∑ x,B x*R*(B x)ᴴ)=R)
    (hnorm : (L*R).trace=1)
    (hinj : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (boundaryMap B m))
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*twoBoundaryDensity B 2 L R).trace=0)
    (omega : QuantumState σ) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
      (hrho : rho.PosDef) (ht : rho.trace=1)
      (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho),
      (∀ n,localDensity A n rho=twoBoundaryDensity B n L R) ∧
      (∀ n,groundSpace A n=groundSpace B n) ∧
      canonicalState A rho hrho.posSemidef ht hf hu=omega ∧ FullConclusion A h := by
  obtain ⟨A,rho,hrho,ht,hu,hf,hdens,hspaces,hstate,hffM,hinj'⟩ :=
    MPSRepresentationData.canonical_data_from_faithful_presentation
      B L R hL hR hleft hright hnorm hinj h hff omega hunique
  have hunique' : ∀ q : QuantumState σ,IsFF q h →
      q=canonicalState A rho hrho.posSemidef ht hf hu := by
    intro q hq
    exact (hunique q hq).trans hstate.symm
  refine ⟨A,rho,hrho,ht,hu,hf,hdens,hspaces,hstate,?_⟩
  exact original_main_common_threshold hdim A rho hrho.posSemidef ht hu hf
    h hh hne hup hffM hinj' hunique' hl

set_option pp.proofs false in
#print main_from_faithful_two_boundary_presentation
#print axioms main_from_faithful_two_boundary_presentation
end B22Continuation.MPSRepresentationMain
