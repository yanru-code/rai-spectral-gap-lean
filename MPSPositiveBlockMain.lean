import MPSRepresentationMain
import MPSMainCommonThreshold
import MPSRepresentationData
import MPSPositiveBlockInjectivity
import MPSGaugeNormalization
import MPSUnitaryGauge
import MPSStationaryExists

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace B22Continuation.MPSPositiveBlockMain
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

open B22Continuation.MPSRepresentationMain B22Continuation.MPSPositiveBlockInjectivity
theorem main_from_one_positive_injective_block
    (hdim : 2≤Fintype.card σ) (B : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hleft : dualTransfer B L=L) (hright : (∑ x,B x*R*(B x)ᴴ)=R)
    (hnorm : (L*R).trace=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap B k))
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
  exact main_from_faithful_two_boundary_presentation hdim B L R hL hR hleft hright hnorm
    ⟨k,positive_block_eventual_injective B k hk hinj⟩ h hh hne hup hff omega hunique hl

set_option pp.proofs false in
#print main_from_one_positive_injective_block
#print axioms main_from_one_positive_injective_block
end B22Continuation.MPSPositiveBlockMain
