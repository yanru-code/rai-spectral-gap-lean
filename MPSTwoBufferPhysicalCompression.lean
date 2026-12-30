import MPSPhysicalEndpointCompression
import MPSActualOuterTrace
import MPSCommonLimitIdentification

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 50000
set_option autoImplicit false
namespace B22Continuation.MPSTwoBufferPhysicalCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSPhysicalEndpointCompression B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSActualOuterTrace
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def physicalEndpointCore (j k : ℕ) (X Y : Matrix σ σ ℂ)
    (B : Matrix (Word σ k) (Word σ k) ℂ) :=
  ((lastEndpoint j X ⊗ₖ B) ⊗ₖ firstEndpoint j Y).submatrix
    (tripleSplit (j+1) k) (tripleSplit (j+1) k)

/-- Simultaneous physical compression by the ACTUAL oldU; arbitrary core,
both physical endpoint directions, exact complex whitening. -/
theorem oldU_endpoint_core_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (j k : ℕ) (X Y : Matrix σ σ ℂ) (B : Matrix (Word σ k) (Word σ k) ℂ) :
    (oldU A rho (j+1) k)ᴴ*physicalEndpointCore j k X Y B*oldU A rho (j+1) k=
      ((endpointMap A false j (actualW rho) X ⊗ₖ B) ⊗ₖ endpointMap A true j (actualW rho) Y) := by
  rw [physicalEndpointCore,reindexed_compression]
  have he : (oldU A rho (j+1) k).submatrix (tripleSplit (j+1) k).symm id=
      (actualU A rho (j+1) ⊗ₖ (1 : Matrix (Word σ k) (Word σ k) ℂ)) ⊗ₖ actualU A rho (j+1) := by
    ext z a
    simp only [oldU,Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
  rw [he]
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [actual_last_endpoint_compression,actual_first_endpoint_compression]

theorem amplify_kronecker {p q v : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype v] [DecidableEq v]
    (F : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (B : Matrix v v ℂ) (X : Matrix p p ℂ) :
    amplify F (B ⊗ₖ X)=B ⊗ₖ F X := by
  ext ⟨a,s⟩ ⟨c,t⟩
  have he : (B ⊗ₖ X).submatrix (fun i => (a,i)) (fun i => (c,i))=B a c • X := by
    ext i l
    rfl
  rw [amplify,he,map_smul]
  rfl

/-- A complete matrix-unit basis bridge to the already verified CP tensor
and arbitrary-core amplification conventions. The H_eff span/placement
and rawTau energy pairing must still be supplied separately. -/
theorem tensor_core_shuffle (n : ℕ) (X Y : Matrix (b×b) (b×b) ℂ)
    (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ((X ⊗ₖ B) ⊗ₖ Y)=(B ⊗ₖ (X ⊗ₖ Y)).submatrix coreOrder coreOrder := by
  ext ⟨⟨a,w⟩,c⟩ ⟨⟨a',w'⟩,c'⟩
  change (X a a'*B w w')*Y c c'=B w w'*(X a a'*Y c c')
  ring

theorem oldU_CP_basis_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (j k : ℕ) (s t u v : σ) (B : Matrix (Word σ k) (Word σ k) ℂ) :
    (oldU A rho (j+1) k)ᴴ*physicalEndpointCore j k (Matrix.single s t 1) (Matrix.single u v 1) B*
      oldU A rho (j+1) k=
    (amplify (tensorChannel (endpointMap A false j (actualW rho)) (endpointMap A true j (actualW rho)))
      (B ⊗ₖ Matrix.single (s,u) (t,v) 1)).submatrix coreOrder coreOrder := by
  rw [oldU_endpoint_core_compression,amplify_kronecker,tensor_single]
  exact tensor_core_shuffle k _ _ B

#print axioms oldU_endpoint_core_compression
#print axioms amplify_kronecker
#print axioms tensor_core_shuffle
#print axioms oldU_CP_basis_compression
end B22Continuation.MPSTwoBufferPhysicalCompression
