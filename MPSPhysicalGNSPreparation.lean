import MPSActualGNSRepresentation
import MPSPhysicalConcatenation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
set_option maxHeartbeats 120000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSLocalParent B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSCanonicalState B22Continuation.MPSActualGNSRepresentation
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def paddingHom (s : ℕ) : (k : ℕ) →
    Matrix (Word σ s) (Word σ s) ℂ →⋆ₐ[ℂ] Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ
  | 0 => StarAlgHom.id ℂ _
  | k+1 => (rightHom (s+k)).comp (paddingHom s k)

theorem paddingHom_apply (s : ℕ) (O : Matrix (Word σ s) (Word σ s) ℂ) :
    ∀ k, paddingHom s k O=rightPad O k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => change embedRight (paddingHom s k O)=embedRight (rightPad O k); rw [ih]

def placementHom (s : ℕ) : (k : ℕ) → Fin (k+1) →
    Matrix (Word σ s) (Word σ s) ℂ →⋆ₐ[ℂ] Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ
  | 0,_ => StarAlgHom.id ℂ _
  | k+1,i => Fin.cases (paddingHom s (k+1)) (fun j => (leftHom (s+k)).comp (placementHom s k j)) i

theorem placementHom_apply (s : ℕ) (O : Matrix (Word σ s) (Word σ s) ℂ) :
    ∀ k i, placementHom s k i O=window O k i := by
  intro k
  induction k with
  | zero => intro i; rfl
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact paddingHom_apply s O (k+1)
    · change embedLeft (placementHom s k j O)=embedLeft (window O k j)
      rw [ih j]

/-- The actual centered contiguous k-site local matrix, including even k. -/
def coreEmbedding (k : ℕ) : Matrix (Word σ k) (Word σ k) ℂ →⋆ₐ[ℂ] QuasiLocal σ :=
  (localToGlobal k).comp (placementHom k (k+1) ⟨k-k/2,by omega⟩)

theorem coreEmbedding_apply (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    coreEmbedding k O=localToGlobal k (blockWindow O (k+k+1) (by omega) ⟨k-k/2,by omega⟩) := by
  change localToGlobal k (placementHom k (k+1) ⟨k-k/2,by omega⟩ O)=_
  rw [placementHom_apply]
  apply congrArg (localToGlobal k)
  exact block_cast_window O (show k+(k+1)=k+k+1 by omega) ⟨k-k/2,by omega⟩

theorem core_expectation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    (canonicalState A rho hr ht hf hu).functional (coreEmbedding k O)=
      (localDensity A k rho*O).trace := by
  rw [coreEmbedding_apply,canonicalState_local,block_expectation A rho hu hf]

theorem core_gns_norm_sq (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (k : ℕ) (O : Matrix (Word σ k) (Word σ k) ℂ) :
    ‖stateVector (canonicalState A rho hr ht hf hu) (coreEmbedding k O)‖^2=
      (localDensity A k rho*(Oᴴ*O)).trace.re := by
  rw [stateVector_norm_sq,← map_star,← map_mul,core_expectation]
  rfl

/-- Explicit finite physical O prepares the GNS vector with precisely the norm
of the original purification vector. No hidden bound on ||O|| is assumed. -/
theorem prepared_gns_norm (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (k : ℕ) (hspan : wordSpan A k=⊤)
    (Z : Matrix (Word σ k) (b×b) ℂ) :
    let O := prepareOperator (coefficient A rho k) Z
    ‖stateVector (canonicalState A rho hrho.posSemidef ht hf hu) (coreEmbedding k O)‖=‖vectorize Z‖ := by
  let O := prepareOperator (coefficient A rho k) Z
  have hg := core_gns_norm_sq A rho hrho.posSemidef ht hf hu k O
  have hp := physical_excitation_norm A rho hrho.posSemidef k O
  have ha := physical_local_action (coefficient A rho k) Z (coefficient_column_injective A rho hrho k hspan)
  change (O ⊗ₖ (1 : Matrix (b×b) (b×b) ℂ))*ᵥ(purification A rho k).ofLp=(vectorize Z).ofLp at ha
  rw [ha] at hp
  have he : ‖stateVector (canonicalState A rho hrho.posSemidef ht hf hu) (coreEmbedding k O)‖^2=‖vectorize Z‖^2 := hg.trans hp.symm
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

#print axioms paddingHom_apply
#print axioms placementHom_apply
#print axioms coreEmbedding_apply
#print axioms core_expectation
#print axioms core_gns_norm_sq
#print axioms prepared_gns_norm
end B22Continuation.MPSPhysicalGNSPreparation
