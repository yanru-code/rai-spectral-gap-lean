import MPSBareCanonicalWitness
import MPSCanonicalQuasilocalState
import MPSGroundProjectionTransport

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSBareTensorState
open B22Continuation.MPSWordNesting B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSGroundProjection B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSCanonicalDensity B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSBareCanonicalWitness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Nonempty b]

structure CanonicalData (B : σ → Matrix b b ℂ) (k : ℕ) where
  A : σ → Matrix b b ℂ
  rho : Matrix b b ℂ
  hrho : rho.PosDef
  ht : rho.trace=1
  hu : (∑ i,A i*(A i)ᴴ)=1
  hf : dualTransfer A rho=rho
  hinj : Function.Injective (boundaryMap A k)
  supports : ∀ n,groundSpace A n=groundSpace B n

theorem canonicalData_nonempty (B : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap B k)) :
    Nonempty (CanonicalData B k) := by
  obtain ⟨r,S,T,A,rho,hr,hST,hTS,hA,hu,hrho,ht,hf,hinjA,hGS⟩ :=
    canonical_witness_from_positive_block B k hk hinj
  exact ⟨⟨A,rho,hrho,ht,hu,hf,hinjA,hGS⟩⟩

def data (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k)) : CanonicalData B k :=
  Classical.choice (canonicalData_nonempty B k hk hinj)

/-- Genuine global state constructed from a bare injective tensor; existence
of normalization data is proved above, not supplied as an input. -/
def bareTensorState (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k)) : QuantumState σ :=
  let d := data B k hk hinj
  canonicalState d.A d.rho d.hrho.posSemidef d.ht d.hf d.hu

theorem bareTensorState_local (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k)) (n : ℕ)
    (O : MPSLocalAlgebraicLimit.LocalMat σ n) :
    (bareTensorState B k hk hinj).functional (localToGlobal n O)=
      (localDensity (data B k hk hinj).A (n+n+1) (data B k hk hinj).rho*O).trace :=
  canonicalState_local (data B k hk hinj).A (data B k hk hinj).rho
    (data B k hk hinj).hrho.posSemidef (data B k hk hinj).ht
    (data B k hk hinj).hf (data B k hk hinj).hu n O

/-- The physical support-FF relation is derived from FF of the genuine global
state. It is NOT an extra premise of the subsequent bare-state main theorem. -/
theorem bareTensorState_ff_support (B : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap B k))
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : IsFF (bareTensorState B k hk hinj) h) : h*groundProjection B 2=0 := by
  let d := data B k hk hinj
  have he := hff 0
  unfold bondElement at he
  rw [bareTensorState_local] at he
  change (localDensity d.A (bondRadius 0+bondRadius 0+1) d.rho*
    MPSCenteredBlockPlacement.blockWindow h (bondRadius 0+bondRadius 0+1)
      (by have := bondRadius_contains 0;omega)
      (MPSActualOBCCompactLimit.bondIndex (bondRadius 0) 0 (bondRadius_contains 0))).trace=0 at he
  rw [block_expectation d.A d.rho d.hu d.hf,Matrix.trace_mul_comm] at he
  have hp : h*groundProjection d.A 2=0 := annihilation_projection_product d.A 2 h
    (local_annihilation d.A 2 (virtualWeight d.rho) (virtualWeight_posDef d.rho d.hrho) h hh (by
      rw [← localDensity_eq_gram];exact he))
  have hP : groundProjection d.A 2=groundProjection B 2 :=
    MPSGroundProjectionTransport.groundProjection_eq_of_groundSpace_eq d.A B 2 (d.supports 2)
  rwa [hP] at hp

set_option pp.fullNames true in
#print axioms canonicalData_nonempty
set_option pp.fullNames true in
#print axioms bareTensorState_local
set_option pp.fullNames true in
#print axioms bareTensorState_ff_support
end B22Continuation.MPSBareTensorState
