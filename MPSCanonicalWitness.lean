import MPSLocalFunctionalIdentification

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 250000
namespace B22Continuation.MPSCanonicalWitness
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSStationaryExists
open B22Continuation.MPSLocalFunctionalIdentification B22Continuation.MPSBoundaryTensor
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def localFunctional (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (n : ℕ) :
    Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ where
  toFun O := (O*localDensity A n rho).trace
  map_add' O V := by rw [Matrix.add_mul,Matrix.trace_add]
  map_smul' c O := by simp only [Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply]

theorem constructed_representation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) :
    MatrixUnitRepresentation (localFunctional A rho) A rho := by
  intro n w v
  change (Matrix.single v w 1*localDensity A n rho).trace=_
  rw [Matrix.trace_single_mul,one_smul]
  rfl

/-- A normalized positive compatible LOCAL state family is actually constructed
from the manuscript's specified unital injective tensor, without a rho/witness
existence hypothesis. Quasi-local extension and equality to a pre-given abstract
omega are separate statements, deliberately not claimed here. -/
theorem canonical_local_witness_exists [Nonempty b] (A : σ → Matrix b b ℂ)
    (hunital : (∑ a, A a*(A a)ᴴ)=1) (ell : ℕ)
    (hinj : Function.Injective (boundaryMap A ell)) :
    ∃ (rho : Matrix b b ℂ)
      (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ),
      rho.PosDef ∧ rho.trace=1 ∧ dualTransfer A rho=rho ∧
      MatrixUnitRepresentation omega A rho ∧
      (∀ n, omega n 1=1) ∧
      (∀ n O, O.PosSemidef → 0 ≤ omega n O) ∧
      (∀ n O, omega (n+1) (embedLeft O)=omega n O ∧ omega (n+1) (embedRight O)=omega n O) := by
  obtain ⟨rho,hrho,htr,hfix⟩ := faithful_stationary_exists A hunital ell hinj
  let omega := localFunctional A rho
  have hrep : MatrixUnitRepresentation omega A rho := constructed_representation A rho
  exact ⟨rho,omega,hrho,htr,hfix,hrep,
    represented_normalization omega A rho hrep htr hfix,
    (fun n O hO => represented_positivity omega A rho hrep hrho.posSemidef n O hO),
    (fun n O => represented_marginals omega A rho hrep hfix hunital n O)⟩

#print axioms constructed_representation
#print axioms canonical_local_witness_exists
end B22Continuation.MPSCanonicalWitness
