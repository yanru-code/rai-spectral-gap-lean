import MPSManuscriptBeta
import MPSStationaryExists
import Mathlib.Data.Matrix.Basis

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSLocalFunctionalIdentification
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSCanonicalState B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSManuscriptBeta B22Continuation.MPSFixedPointFaithfulness
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem functional_from_matrix_units (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (D : Matrix ι ι ℂ)
    (hunits : ∀ i j, f (Matrix.single i j 1)=D j i) : ∀ O, f O=(O*D).trace := by
  intro O
  refine Matrix.induction_on' (P := fun O => f O=(O*D).trace) O ?_ ?_ ?_
  · simp
  · intro U V hU hV
    simp only [map_add,Matrix.add_mul,Matrix.trace_add,hU,hV]
  · intro i j a
    have he : Matrix.single i j a=a • Matrix.single i j (1 : ℂ) := by simp
    rw [he,map_smul,hunits]
    simp only [Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_single_mul,one_smul]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def MatrixUnitRepresentation (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) : Prop :=
  ∀ n w v, omega n (Matrix.single v w 1)=(rho*wordProduct A w*(wordProduct A v)ᴴ).trace

/-- The matrix-unit definition and ALL-local-operator formulation are equivalent.
This does not create a representation of an otherwise unrepresented state. -/
theorem representation_iff (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) : MatrixUnitRepresentation omega A rho ↔
      ∀ n O, omega n O=manuscriptExpectation A n rho O := by
  constructor
  · intro h n O
    rw [all_local_expectations]
    exact functional_from_matrix_units (omega n) (localDensity A n rho) (fun i j => h n j i) O
  · intro h n w v
    rw [h n, matrix_unit_order]

theorem represented_normalization (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrep : MatrixUnitRepresentation omega A rho)
    (htr : rho.trace=1) (hfix : dualTransfer A rho=rho) : ∀ n, omega n 1=1 := by
  intro n
  rw [(representation_iff omega A rho).mp hrep n,all_local_expectations,Matrix.one_mul,
    localDensity_trace_one A rho htr hfix n]

theorem represented_positivity (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrep : MatrixUnitRepresentation omega A rho)
    (hrho : rho.PosSemidef) (n : ℕ) (O : Matrix (Word σ n) (Word σ n) ℂ) (hO : O.PosSemidef) :
    0 ≤ omega n O := by
  rw [(representation_iff omega A rho).mp hrep n O,all_local_expectations]
  exact hO.trace_mul_nonneg (localDensity_psd A n rho hrho)

theorem represented_marginals (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrep : MatrixUnitRepresentation omega A rho)
    (hfix : dualTransfer A rho=rho) (hunital : (∑ a, A a*(A a)ᴴ)=1)
    (n : ℕ) (O : Matrix (Word σ n) (Word σ n) ℂ) :
    omega (n+1) (embedLeft O)=omega n O ∧ omega (n+1) (embedRight O)=omega n O := by
  have he := (representation_iff omega A rho).mp hrep
  have hL : traceLeft (localDensity A (n+1) rho)=localDensity A n rho := by
    ext w v
    change (∑ a, localDensity A (n+1) rho (Fin.cons a w) (Fin.cons a v))=localDensity A n rho w v
    exact left_marginal A n rho hfix w v
  have hR : traceRight (localDensity A (n+1) rho)=localDensity A n rho := by
    ext w v
    change (∑ a, localDensity A (n+1) rho (Fin.snoc w a) (Fin.snoc v a))=localDensity A n rho w v
    exact right_marginal A n rho hunital w v
  constructor
  · rw [he (n+1),he n,all_local_expectations,all_local_expectations,
      Matrix.trace_mul_comm (embedLeft O),← traceLeft_pairing,hL,Matrix.trace_mul_comm]
  · rw [he (n+1),he n,all_local_expectations,all_local_expectations,
      Matrix.trace_mul_comm (embedRight O),← traceRight_pairing,hR,Matrix.trace_mul_comm]

/-- Finite beta for a genuinely bound local functional omega, with its physical
FF equation omega_2(h)=0. Matrix-unit representation is the explicit scope. -/
theorem represented_omega_beta (omega : ∀ n, Matrix (Word σ n) (Word σ n) ℂ →ₗ[ℂ] ℂ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrep : MatrixUnitRepresentation omega A rho)
    (hinj : ∃ ell, ∀ m, ell ≤ m → Function.Injective (manuscriptMap A m))
    (hrho : rho.PosSemidef) (htr : rho.trace=1) (hfix : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hff : omega 2 h=0) :
    ∃ s n0 : ℕ, 2 ≤ s ∧ ∀ n, n0 ≤ n → ∃ (hR : s ≤ n+1) (h2R : 2 ≤ n+1),
      HasManuscriptBeta A s n hR h h2R := by
  apply manuscript_beta_eventual A hinj rho hrho htr hfix h hh hne
  rwa [← (representation_iff omega A rho).mp hrep 2 h]

#print axioms functional_from_matrix_units
#print axioms representation_iff
#print axioms represented_normalization
#print axioms represented_positivity
#print axioms represented_marginals
#print axioms represented_omega_beta
end B22Continuation.MPSLocalFunctionalIdentification
