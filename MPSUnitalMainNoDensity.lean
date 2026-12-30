import MPSRepresentationMain
import MPSPositiveBlockInjectivity
import MPSStationaryExists
import MPSAuxiliaryPaddingDescent

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace B22Continuation.MPSUnitalMainNoDensity
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSMainCommonThreshold B22Continuation.MPSRepresentationMain
open B22Continuation.MPSStationaryExists B22Continuation.MPSPositiveBlockInjectivity
open B22Continuation.MPSGroundProjection B22Continuation.MPSAuxiliaryPaddingDescent
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Nonempty b]

/-- Stationary density is constructed, not supplied. The support condition is
explicit representation data for physical FF, not asserted to follow here
from an otherwise undefined abstract ground-state presentation. -/
theorem unital_support_main
    (hdim : 2≤Fintype.card σ) (A : σ → Matrix b b ℂ)
    (hu : (∑ x,A x*(A x)ᴴ)=1)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap A k))
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hsupport : h*groundProjection A 2=0)
    (omega : QuantumState σ) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
      (hf : dualTransfer A rho=rho),
      canonicalState A rho hrho.posSemidef ht hf hu=omega ∧ FullConclusion A h := by
  obtain ⟨rho,hrho,ht,hf⟩ := faithful_stationary_exists A hu k hinj
  have hzero : h*localDensity A 2 rho=0 := by
    calc
      _ = h*(groundProjection A 2*localDensity A 2 rho) := by rw [density_ground_support]
      _ = (h*groundProjection A 2)*localDensity A 2 rho := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hsupport,Matrix.zero_mul]
  have hffD : (h*localDensity A 2 rho).trace=0 := by rw [hzero,Matrix.trace_zero]
  have hffM : manuscriptExpectation A 2 rho h=0 := by rw [all_local_expectations];exact hffD
  have hstate := canonicalState_eq_omega omega h hunique A rho hrho.posSemidef ht hf hu hffD
  have hunique' : ∀ q : QuantumState σ,IsFF q h →
      q=canonicalState A rho hrho.posSemidef ht hf hu :=
    fun q hq => (hunique q hq).trans hstate.symm
  have hinj' : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m) :=
    ⟨k,fun m hm => (manuscript_injective_iff A m).mpr (positive_block_eventual_injective A k hk hinj m hm)⟩
  exact ⟨rho,hrho,ht,hf,hstate,original_main_common_threshold hdim A rho hrho.posSemidef ht
    hu hf h hh hne hup hffM hinj' hunique' hl⟩

set_option pp.proofs false in
#print unital_support_main
#print axioms unital_support_main
end B22Continuation.MPSUnitalMainNoDensity
