import MPSTwoBufferPhysicalCompression

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSArbitraryCoreCPCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSTwoBufferPhysicalCompression B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSActualOuterTrace
variable {p q k : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype k] [DecidableEq k]

def coreSlice (X : Matrix (k×p) (k×p) ℂ) (i j : p) : Matrix k k ℂ :=
  X.submatrix (fun a => (a,i)) (fun a => (a,j))

theorem core_block_decomposition (X : Matrix (k×p) (k×p) ℂ) :
    X=∑ i : p,∑ j : p,coreSlice X i j ⊗ₖ Matrix.single i j 1 := by
  ext ⟨a,s⟩ ⟨b,t⟩
  simp [coreSlice,Matrix.sum_apply,Matrix.kronecker_apply,Matrix.single,Matrix.of_apply,ite_and]

theorem amplify_sum {z : Type*} [Fintype z]
    (F : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (X : z → Matrix (k×p) (k×p) ℂ) :
    amplify F (∑ i,X i)=∑ i,amplify F (X i) := by
  ext ⟨a,s⟩ ⟨b,t⟩
  have he : (∑ i,X i).submatrix (fun c => (a,c)) (fun c => (b,c))=
      ∑ i,(X i).submatrix (fun c => (a,c)) (fun c => (b,c)) := by ext c d; simp
  rw [amplify,he,map_sum]
  simp only [Matrix.sum_apply,amplify]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Complete endpoint/core physical extension, with BOTH endpoint matrix
units retained. Its literal contiguous-window identification is a separate obligation. -/
def physicalExtension (j n : ℕ) (X : Matrix (Word σ n×(σ×σ)) (Word σ n×(σ×σ)) ℂ) :=
  ∑ p : σ×σ,∑ q : σ×σ,
    physicalEndpointCore j n (Matrix.single p.1 q.1 1) (Matrix.single p.2 q.2 1) (coreSlice X p q)

/-- Full arbitrary-input, arbitrary-core physical-to-CP compression.
No separability of H_eff, positivity, normalization or unital finite image is assumed. -/
theorem arbitrary_oldU_CP_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (j n : ℕ) (X : Matrix (Word σ n×(σ×σ)) (Word σ n×(σ×σ)) ℂ) :
    (oldU A rho (j+1) n)ᴴ*physicalExtension j n X*oldU A rho (j+1) n=
      (amplify (tensorChannel (endpointMap A false j (actualW rho)) (endpointMap A true j (actualW rho))) X).submatrix
        coreOrder coreOrder := by
  rw [physicalExtension]
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [oldU_CP_basis_compression]
  conv_rhs => rw [core_block_decomposition X]
  simp only [amplify_sum]
  ext a b
  simp only [Matrix.sum_apply,Matrix.submatrix_apply]

#print axioms core_block_decomposition
#print axioms amplify_sum
#print axioms arbitrary_oldU_CP_compression
end B22Continuation.MPSArbitraryCoreCPCompression
