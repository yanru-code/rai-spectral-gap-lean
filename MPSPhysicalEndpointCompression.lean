import MPSWhiteningTensorFormula
import MPSActualEndpointMixing

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalEndpointCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSActualEndpointMixing
open B22Continuation.MPSCanonicalWhitening
variable {p q v : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  [Fintype v] [DecidableEq v]

def physicalKraus (K : q → Matrix p v ℂ) : Matrix (p×q) v ℂ := fun z a => K z.2 z.1 a

theorem kraus_physical_compression (K : q → Matrix p v ℂ) (X : Matrix p p ℂ) :
    (physicalKraus K)ᴴ*(X ⊗ₖ (1 : Matrix q q ℂ))*physicalKraus K=krausMap K X := by
  ext a b
  simp [physicalKraus,krausMap,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,
    apply_ite,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  exact Finset.sum_comm

theorem reindexed_compression {w : Type*} [Fintype w] [DecidableEq w]
    (U : Matrix w v ℂ) (e : w≃p) (X : Matrix p p ℂ) :
    Uᴴ*X.submatrix e e*U=(U.submatrix e.symm id)ᴴ*X*(U.submatrix e.symm id) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
  rw [← e.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← e.symm.sum_comp]
  simp only [e.apply_symm_apply]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def firstEndpoint (j : ℕ) (X : Matrix σ σ ℂ) :=
  (X ⊗ₖ (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix (firstSplit j) (firstSplit j)

theorem first_gamma_compression (A : σ → Matrix b b ℂ) (j : ℕ) (X : Matrix σ σ ℂ) :
    (gamma A (j+1))ᴴ*firstEndpoint j X*gamma A (j+1)=krausMap (leftKraus A j) X := by
  rw [firstEndpoint,reindexed_compression]
  have he : (gamma A (j+1)).submatrix (firstSplit j).symm id=physicalKraus (leftKraus A j) := by
    ext ⟨s,w⟩ z
    rfl
  rw [he,kraus_physical_compression]

/-- Exact physical endpoint compression equals the pre-existing finite CP
endpointMap, including arbitrary complex whitening. Its I image is not assumed I. -/
theorem first_whitened_compression (A : σ → Matrix b b ℂ) (j : ℕ)
    (W : Matrix (b×b) (b×b) ℂ) (X : Matrix σ σ ℂ) :
    (gamma A (j+1)*W)ᴴ*firstEndpoint j X*(gamma A (j+1)*W)=endpointMap A true j W X := by
  rw [Matrix.conjTranspose_mul]
  change Wᴴ*(gamma A (j+1))ᴴ*firstEndpoint j X*(gamma A (j+1)*W)=Wᴴ*_ *W
  calc
    _ = Wᴴ*((gamma A (j+1))ᴴ*firstEndpoint j X*gamma A (j+1))*W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [first_gamma_compression]; simp only [ite_true]

def physicalKrausRight (K : q → Matrix p v ℂ) : Matrix (q×p) v ℂ := fun z a => K z.1 z.2 a

theorem kraus_right_physical_compression (K : q → Matrix p v ℂ) (X : Matrix p p ℂ) :
    (physicalKrausRight K)ᴴ*((1 : Matrix q q ℂ) ⊗ₖ X)*physicalKrausRight K=krausMap K X := by
  have hswap : (X ⊗ₖ (1 : Matrix q q ℂ)).submatrix (Equiv.prodComm q p) (Equiv.prodComm q p)=
      (1 : Matrix q q ℂ) ⊗ₖ X := by
    ext ⟨w,s⟩ ⟨z,t⟩
    simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Equiv.prodComm_apply]
    exact mul_comm _ _
  rw [← hswap,reindexed_compression]
  have he : (physicalKrausRight K).submatrix (Equiv.prodComm q p).symm id=physicalKraus K := by
    ext ⟨s,w⟩ a
    rfl
  rw [he,kraus_physical_compression]

def lastEndpoint (j : ℕ) (X : Matrix σ σ ℂ) :=
  ((1 : Matrix (Word σ j) (Word σ j) ℂ) ⊗ₖ X).submatrix (lastSplit j) (lastSplit j)

theorem last_gamma_compression (A : σ → Matrix b b ℂ) (j : ℕ) (X : Matrix σ σ ℂ) :
    (gamma A (j+1))ᴴ*lastEndpoint j X*gamma A (j+1)=krausMap (rightKraus A j) X := by
  rw [lastEndpoint,reindexed_compression]
  have he : (gamma A (j+1)).submatrix (lastSplit j).symm id=physicalKrausRight (rightKraus A j) := by
    ext ⟨w,s⟩ z
    rfl
  rw [he,kraus_right_physical_compression]

theorem last_whitened_compression (A : σ → Matrix b b ℂ) (j : ℕ)
    (W : Matrix (b×b) (b×b) ℂ) (X : Matrix σ σ ℂ) :
    (gamma A (j+1)*W)ᴴ*lastEndpoint j X*(gamma A (j+1)*W)=endpointMap A false j W X := by
  rw [Matrix.conjTranspose_mul]
  change Wᴴ*(gamma A (j+1))ᴴ*lastEndpoint j X*(gamma A (j+1)*W)=Wᴴ*_ *W
  calc
    _ = Wᴴ*((gamma A (j+1))ᴴ*lastEndpoint j X*gamma A (j+1))*W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [last_gamma_compression]; simp only [Bool.false_eq_true,ite_false]

theorem actual_first_endpoint_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (j : ℕ) (X : Matrix σ σ ℂ) :
    (actualU A rho (j+1))ᴴ*firstEndpoint j X*actualU A rho (j+1)=
      endpointMap A true j (actualW rho) X := first_whitened_compression A j (actualW rho) X

theorem actual_last_endpoint_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (j : ℕ) (X : Matrix σ σ ℂ) :
    (actualU A rho (j+1))ᴴ*lastEndpoint j X*actualU A rho (j+1)=
      endpointMap A false j (actualW rho) X := last_whitened_compression A j (actualW rho) X

#print axioms kraus_physical_compression
#print axioms reindexed_compression
#print axioms first_gamma_compression
#print axioms first_whitened_compression
#print axioms kraus_right_physical_compression
#print axioms last_gamma_compression
#print axioms last_whitened_compression
#print axioms actual_first_endpoint_compression
#print axioms actual_last_endpoint_compression
end B22Continuation.MPSPhysicalEndpointCompression
