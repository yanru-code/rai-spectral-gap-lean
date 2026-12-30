import MPSLocalExcitationPreparation
import MPSCanonicalState

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSPurificationNorms
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalDensity B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSFixedPointFaithfulness
variable {i j : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

def vectorize (C : Matrix i j ℂ) : EuclideanSpace ℂ (i×j) :=
  WithLp.toLp 2 (fun p => C p.1 p.2)

theorem vectorize_norm_sq (C : Matrix i j ℂ) : ‖vectorize C‖^2=(C*Cᴴ).trace.re := by
  simp [vectorize,EuclideanSpace.norm_sq_eq,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]

theorem vectorize_action (O : Matrix i i ℂ) (C : Matrix i j ℂ) :
    (O ⊗ₖ (1 : Matrix j j ℂ))*ᵥ(vectorize C).ofLp=(vectorize (O*C)).ofLp := by
  funext p
  simp [vectorize,Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Matrix.mul_apply]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem coefficient_reduced_density (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (k : ℕ) :
    coefficient A rho k*(coefficient A rho k)ᴴ=localDensity A k rho := by
  have hs : (CFC.sqrt rho).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)).isHermitian
  have hs2 : CFC.sqrt rho*CFC.sqrt rho=rho := CFC.sqrt_mul_sqrt_self rho hrho.nonneg
  have hQ : virtualWeight (CFC.sqrt rho)*(virtualWeight (CFC.sqrt rho))ᴴ=virtualWeight rho := by
    rw [virtualWeight,virtualWeight,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,hs.eq,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.transpose_mul,hs2]
  calc
    _ = boundaryMatrix A k*(virtualWeight (CFC.sqrt rho)*(virtualWeight (CFC.sqrt rho))ᴴ)*(boundaryMatrix A k)ᴴ := by
      simp only [coefficient,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = localDensity A k rho := by rw [hQ,localDensity_eq_gram]; rfl

def purification (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) := vectorize (coefficient A rho k)

theorem purification_norm_one (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho) (k : ℕ) :
    ‖purification A rho k‖=1 := by
  have hh : ‖purification A rho k‖^2=1 := by
    rw [purification,vectorize_norm_sq,coefficient_reduced_density A rho hrho,
      localDensity_trace_one A rho ht hf,Complex.one_re]
  nlinarith [norm_nonneg (purification A rho k)]

/-- Exact norm/expectation identity needed for the GNS local isometry.
The operator acts only on the physical core, with the full virtual factor retained. -/
theorem physical_excitation_norm (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    ‖WithLp.toLp 2 ((O ⊗ₖ (1 : Matrix (b×b) (b×b) ℂ))*ᵥ(purification A rho k).ofLp)‖^2=
      (localDensity A k rho*(Oᴴ*O)).trace.re := by
  rw [purification,vectorize_action]
  change ‖vectorize (O*coefficient A rho k)‖^2=_
  rw [vectorize_norm_sq,Matrix.conjTranspose_mul]
  have he : (O*coefficient A rho k)*((coefficient A rho k)ᴴ*Oᴴ)=
      O*(coefficient A rho k*(coefficient A rho k)ᴴ)*Oᴴ := by simp only [Matrix.mul_assoc]
  rw [he,coefficient_reduced_density A rho hrho]
  have ht : (O*localDensity A k rho*Oᴴ).trace=(localDensity A k rho*(Oᴴ*O)).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm O (localDensity A k rho*Oᴴ)
  exact congrArg Complex.re ht

#print axioms vectorize_norm_sq
#print axioms vectorize_action
#print axioms coefficient_reduced_density
#print axioms purification_norm_one
#print axioms physical_excitation_norm
end B22Continuation.MPSPurificationNorms
