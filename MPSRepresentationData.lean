import MPSCanonicalQuasilocalState
import MPSGaugeNormalization
import MPSUnitaryGauge
import MPSStationaryExists

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace B22Continuation.MPSRepresentationData
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSSimilarityGauge B22Continuation.MPSGaugeNormalization
open B22Continuation.MPSUnitaryGauge
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]


theorem canonical_data_from_faithful_presentation
    (B : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hleft : dualTransfer B L=L) (hright : (∑ x,B x*R*(B x)ᴴ)=R)
    (hnorm : (L*R).trace=1)
    (hinj : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (boundaryMap B m))
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hff : (h*twoBoundaryDensity B 2 L R).trace=0)
    (omega : QuantumState σ) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    :
    ∃ (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
      (hrho : rho.PosDef) (ht : rho.trace=1)
      (hu : (∑ x,A x*(A x)ᴴ)=1) (hf : dualTransfer A rho=rho),
      (∀ n,localDensity A n rho=twoBoundaryDensity B n L R) ∧
      (∀ n,groundSpace A n=groundSpace B n) ∧
      canonicalState A rho hrho.posSemidef ht hf hu=omega ∧
      manuscriptExpectation A 2 rho h=0 ∧
      (∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m)) := by
  obtain ⟨S,T,hST,hTS,hu,hrho,ht,hf,hdens⟩ :=
    canonicalize_faithful_fixed_points B L R hL hR hleft hright hnorm
  let A := gauge B S T
  let rho := Sᴴ*L*S
  have hffD : (h*localDensity A 2 rho).trace=0 := by
    rw [hdens 2]
    exact hff
  have hffM : manuscriptExpectation A 2 rho h=0 := by
    rw [all_local_expectations]
    exact hffD
  have hstate : canonicalState A rho hrho.posSemidef ht hf hu=omega :=
    canonicalState_eq_omega omega h hunique A rho hrho.posSemidef ht hf hu hffD
  have hinj' : ∃ r : ℕ,∀ m : ℕ,r≤m → Function.Injective (manuscriptMap A m) := by
    obtain ⟨r,hr⟩ := hinj
    exact ⟨r,fun m hm => (manuscript_injective_iff A m).mpr
      (injectivity_gauge B S T hST hTS m (hr m hm))⟩
  exact ⟨A,rho,hrho,ht,hu,hf,hdens,(fun n => groundSpace_gauge B S T hST hTS n),hstate,hffM,hinj'⟩

set_option pp.proofs false in
#print canonical_data_from_faithful_presentation
#print axioms canonical_data_from_faithful_presentation
end B22Continuation.MPSRepresentationData
