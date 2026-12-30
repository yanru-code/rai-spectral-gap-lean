import MPSAbstractStateMain
import MPSAuxiliaryPaddingDescent

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 90000
namespace B22Continuation.MPSFaithfulPresentationStateBridge
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalDensity
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSAuxiliaryPaddingDescent
open B22Continuation.MPSBareTensorState B22Continuation.MPSAbstractStateMain
open B22Continuation.MPSGroundProjectionTransport B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSRepresentationData B22Continuation.MPSPositiveBlockInjectivity
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSSimilarityGauge
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Nonempty b]

theorem bareTensorState_FF_of_support (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k)) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hs : h*groundProjection B 2=0) : IsFF (bareTensorState B k hk hinj) h := by
  let d := data B k hk hinj
  have hP := groundProjection_eq_of_groundSpace_eq d.A B 2 (d.supports 2)
  have hz : h*localDensity d.A 2 d.rho=0 := by
    calc
      _ = h*(groundProjection d.A 2*localDensity d.A 2 d.rho) := by rw [density_ground_support]
      _ = (h*groundProjection B 2)*localDensity d.A 2 d.rho := by rw [← Matrix.mul_assoc,hP]
      _ = 0 := by rw [hs,Matrix.zero_mul]
  exact canonicalState_FF d.A d.rho d.hrho.posSemidef d.ht d.hf d.hu h
    (by rw [hz,Matrix.trace_zero])

/-- An arbitrary faithful two-boundary zero-energy presentation yields the
new explicit abstract-state predicate. The latter is DERIVED here. -/
theorem faithful_presentation_has_bare_representation
    (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k))
    (L R : Matrix b b ℂ) (hL : L.PosDef) (hR : R.PosDef)
    (hl : dualTransfer B L=L) (hr : (∑ i,B i*R*(B i)ᴴ)=R) (hnorm : (L*R).trace=1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*twoBoundaryDensity B 2 L R).trace=0)
    (omega : QuantumState σ) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega) :
    HasBareInjectiveRepresentation (b:=b) omega := by
  obtain ⟨A,rho,hrho,ht,hu,hf,hdens,hGS,hstate,hffM,hinjA⟩ :=
    canonical_data_from_faithful_presentation B L R hL hR hl hr hnorm
      ⟨k,positive_block_eventual_injective B k hk hinj⟩ h hff omega hunique
  have he : (h*localDensity A 2 rho).trace=0 := by rw [hdens 2];exact hff
  have hp : h*groundProjection A 2=0 := annihilation_projection_product A 2 h
    (local_annihilation A 2 (virtualWeight rho) (virtualWeight_posDef rho hrho) h hh (by
      rw [← localDensity_eq_gram];exact he))
  have hP := groundProjection_eq_of_groundSpace_eq A B 2 (hGS 2)
  have hs : h*groundProjection B 2=0 := by rwa [hP] at hp
  exact ⟨B,k,hk,hinj,hunique _ (bareTensorState_FF_of_support B k hk hinj h hs)⟩

set_option pp.fullNames true in
#print axioms bareTensorState_FF_of_support
set_option pp.fullNames true in
#print axioms faithful_presentation_has_bare_representation
end B22Continuation.MPSFaithfulPresentationStateBridge
