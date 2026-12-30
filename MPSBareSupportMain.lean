import MPSBareCanonicalWitness
import MPSUnitalMainNoDensity
import MPSGroundProjectionTransport

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Topology
set_option autoImplicit false
set_option maxHeartbeats 60000
namespace B22Continuation.MPSBareSupportMain
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSRepresentationMain
open B22Continuation.MPSBareCanonicalWitness B22Continuation.MPSUnitalMainNoDensity
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Nonempty b]

/-- Main theorem with a bare tensor and physical support-FF. Canonicality,
faithful stationary density and eventual injectivity are derived, not supplied.
The support-FF premise is explicit and is not claimed here to follow from an
undefined external meaning of MPS ground state. -/
theorem bare_tensor_support_main
    (hdim : 2≤Fintype.card σ) (B : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap B k))
    (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hsupport : h*groundProjection B 2=0)
    (omega : QuantumState σ) (hunique : ∀ q : QuantumState σ,IsFF q h → q=omega)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ (A : σ → Matrix b b ℂ),
      (∀ n,groundSpace A n=groundSpace B n) ∧ FullConclusion A h := by
  obtain ⟨r,S,T,A,rho,hr,hST,hTS,hA,hu,hrho,ht,hstat,hinjA,hGS⟩ :=
    canonical_witness_from_positive_block B k hk hinj
  have hP : groundProjection A 2=groundProjection B 2 :=
    MPSGroundProjectionTransport.groundProjection_eq_of_groundSpace_eq A B 2 (hGS 2)
  obtain ⟨rho',hrho',ht',hf',hstate,hmain⟩ :=
    unital_support_main hdim A hu k hk hinjA h hh hne hup (by rwa [hP]) omega hunique hl
  exact ⟨A,hGS,hmain⟩

set_option pp.proofs false in
#print bare_tensor_support_main
set_option pp.fullNames true in
#print axioms bare_tensor_support_main
end B22Continuation.MPSBareSupportMain
