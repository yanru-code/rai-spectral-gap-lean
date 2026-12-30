import MPSPhysicalGNSPreparation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
set_option maxHeartbeats 100000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPhysicalGNSOverlap
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSActualGNSRepresentation B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
variable {i j : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

theorem vectorize_inner (C Z : Matrix i j ℂ) :
    ⟪vectorize C,vectorize Z⟫_ℂ=(Cᴴ*Z).trace := by
  simp [vectorize,PiLp.inner_apply,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,mul_comm]
  exact Finset.sum_comm

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- The ground overlap is exactly preserved by the actual finite physical
preparation and its GNS vector, with arbitrary complex/non-diagonal rho. -/
theorem prepared_gns_overlap (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (k : ℕ) (hspan : wordSpan A k=⊤)
    (Z : Matrix (Word σ k) (b×b) ℂ) :
    let O := prepareOperator (coefficient A rho k) Z
    let omega := canonicalState A rho hrho.posSemidef ht hf hu
    ⟪stateVector omega 1,stateVector omega (coreEmbedding k O)⟫_ℂ=
      ⟪purification A rho k,vectorize Z⟫_ℂ := by
  let C := coefficient A rho k
  let O := prepareOperator C Z
  change ⟪stateVector (canonicalState A rho hrho.posSemidef ht hf hu) 1,
    stateVector (canonicalState A rho hrho.posSemidef ht hf hu) (coreEmbedding k O)⟫_ℂ=
    ⟪vectorize C,vectorize Z⟫_ℂ
  rw [omega_overlap,core_expectation,vectorize_inner,← coefficient_reduced_density A rho hrho.posSemidef]
  have hOC : O*C=Z := prepareOperator_mul C Z (coefficient_column_injective A rho hrho k hspan)
  calc
    _ = (Cᴴ*(O*C)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm C (Cᴴ*O)
    _ = _ := by rw [hOC]

#print axioms vectorize_inner
#print axioms prepared_gns_overlap
end B22Continuation.MPSPhysicalGNSOverlap
