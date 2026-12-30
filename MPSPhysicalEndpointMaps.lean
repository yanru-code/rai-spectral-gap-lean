import MPSWordEndpointChoi
import MPSBoundaryTensor
import MPSFaithfulDensity

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalEndpointMaps
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSWordNesting
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSFaithfulDensity
variable {m n q t : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q] [Fintype t] [DecidableEq t]

def splitMatrix (K : q → Matrix m n ℂ) : Matrix (m×q) n ℂ := fun aw b => K aw.2 aw.1 b

theorem kraus_compression (K : q → Matrix m n ℂ) (X : Matrix m m ℂ) :
    krausMap K X=(splitMatrix K)ᴴ*(X ⊗ₖ (1 : Matrix q q ℂ))*splitMatrix K := by
  ext a b
  simp [krausMap,splitMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_comm

theorem compression_reindex (G : Matrix t n ℂ) (e : (m×q) ≃ t) (Z : Matrix (m×q) (m×q) ℂ) :
    (G.submatrix e id)ᴴ*Z*(G.submatrix e id)=Gᴴ*(Z.submatrix e.symm e.symm)*G := by
  have hZ : Z=(Z.submatrix e.symm e.symm).submatrix e e := by simp
  rw [Matrix.conjTranspose_submatrix]
  conv_lhs => rw [hZ]
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem gamma_boundary_reindex (A : σ → Matrix b b ℂ) (j : ℕ) :
    gamma A j=(boundaryMatrix A j).submatrix id Prod.swap := rfl

theorem left_split (A : σ → Matrix b b ℂ) (j : ℕ) :
    splitMatrix (leftKraus A j)=(gamma A (j+1)).submatrix (firstSplit j).symm id := by
  ext ⟨s,w⟩ ab; rfl

/-- Actual first physical endpoint in the original Word tensor coordinates. -/
theorem left_physical_compression (A : σ → Matrix b b ℂ) (j : ℕ) (X : Matrix σ σ ℂ) :
    krausMap (leftKraus A j) X=(gamma A (j+1))ᴴ*
      (X ⊗ₖ (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix (firstSplit j) (firstSplit j)*gamma A (j+1) := by
  rw [kraus_compression,left_split,compression_reindex]
  rfl

def rightEquiv (j : ℕ) : (σ×Word σ j) ≃ Word σ (j+1) :=
  (Equiv.prodComm _ _).trans (lastSplit j).symm

theorem right_split (A : σ → Matrix b b ℂ) (j : ℕ) :
    splitMatrix (rightKraus A j)=(gamma A (j+1)).submatrix (rightEquiv j) id := by
  ext ⟨s,w⟩ ab; rfl

theorem right_observable (j : ℕ) (X : Matrix σ σ ℂ) :
    (X ⊗ₖ (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix (rightEquiv j).symm (rightEquiv j).symm=
      ((1 : Matrix (Word σ j) (Word σ j) ℂ) ⊗ₖ X).submatrix (lastSplit j) (lastSplit j) := by
  ext u v
  change X ((lastSplit j u).2) ((lastSplit j v).2)*
    (1 : Matrix (Word σ j) (Word σ j) ℂ) ((lastSplit j u).1) ((lastSplit j v).1)=
      (1 : Matrix (Word σ j) (Word σ j) ℂ) ((lastSplit j u).1) ((lastSplit j v).1)*
        X ((lastSplit j u).2) ((lastSplit j v).2)
  exact mul_comm _ _

theorem right_physical_compression (A : σ → Matrix b b ℂ) (j : ℕ) (X : Matrix σ σ ℂ) :
    krausMap (rightKraus A j) X=(gamma A (j+1))ᴴ*
      ((1 : Matrix (Word σ j) (Word σ j) ℂ) ⊗ₖ X).submatrix (lastSplit j) (lastSplit j)*gamma A (j+1) := by
  rw [kraus_compression,right_split,compression_reindex,right_observable]

theorem left_identity_gram (A : σ → Matrix b b ℂ) (j : ℕ) :
    krausMap (leftKraus A j) 1=wordGram A (j+1) := by
  rw [left_physical_compression,Matrix.one_kronecker_one,Matrix.submatrix_one_equiv,Matrix.mul_one]
  rfl

/-- The finite whitened map is generally NOT unital: its value on I is
the exact whitened Gram. Only a separately proved limit may replace it by I. -/
theorem whitened_identity_gram (A : σ → Matrix b b ℂ) (j : ℕ) (W : Matrix (b×b) (b×b) ℂ) :
    postCongruence (krausMap (leftKraus A j)) W 1=Wᴴ*wordGram A (j+1)*W := by
  change Wᴴ*krausMap (leftKraus A j) 1*W=_
  rw [left_identity_gram]

#print axioms kraus_compression
#print axioms compression_reindex
#print axioms gamma_boundary_reindex
#print axioms left_physical_compression
#print axioms right_physical_compression
#print axioms whitened_identity_gram
end B22Continuation.MPSPhysicalEndpointMaps
