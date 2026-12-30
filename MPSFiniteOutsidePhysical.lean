import MPSFinitePlacedEndpoint

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 150000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteOutsidePhysical
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSDoubleEndpointChoi
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSPhysicalEndpointCompression B22Continuation.MPSFinitePlacedEndpoint
open B22Continuation.MPSNormalizedBuffer
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def outsideReorder (j : ℕ) : (σ×(Word σ j×σ)) ≃ ((σ×σ)×Word σ j) where
  toFun z := ((z.1,z.2.2),z.2.1)
  invFun z := (z.1.1,(z.2,z.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def outsideSplit (j : ℕ) : Word σ (j+2) ≃ ((σ×σ)×Word σ j) :=
  ((firstSplit (j+1)).trans (Equiv.prodCongr (Equiv.refl σ) (lastSplit j))).trans (outsideReorder j)

def outsideObservable (j : ℕ) (X : Matrix (σ×σ) (σ×σ) ℂ) :=
  ((X.submatrix (Equiv.prodComm σ σ) (Equiv.prodComm σ σ)) ⊗ₖ
    (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix (outsideSplit j) (outsideSplit j)

def outsideU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) :=
  (gamma A (j+2)*actualW rho).submatrix id (Equiv.prodComm b b)

theorem outside_gamma_split (A : σ → Matrix b b ℂ) (j : ℕ) :
    (gamma A (j+2)).submatrix (outsideSplit j).symm id=physicalKraus (doubleKraus A j) := by
  ext ⟨⟨s,p⟩,w⟩ ab
  rfl

theorem double_gamma_compression (A : σ → Matrix b b ℂ) (j : ℕ)
    (X : Matrix (σ×σ) (σ×σ) ℂ) :
    (gamma A (j+2))ᴴ*(X ⊗ₖ (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix
      (outsideSplit j) (outsideSplit j)*gamma A (j+2)=krausMap (doubleKraus A j) X := by
  rw [reindexed_compression,outside_gamma_split,kraus_physical_compression]

theorem column_reindex_compression {i v : Type*} [Fintype i] [DecidableEq i] [Fintype v] [DecidableEq v]
    (U : Matrix i v ℂ) (O : Matrix i i ℂ) (e : Equiv.Perm v) :
    (U.submatrix id e)ᴴ*O*U.submatrix id e=(Uᴴ*O*U).submatrix e e := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]

/-- Exact FINITE physical Word state compression, including both endpoint
and virtual swaps and the actual whitening. No limit map is substituted. -/
theorem finite_outside_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (X : Matrix (σ×σ) (σ×σ) ℂ) :
    (outsideU A rho j)ᴴ*outsideObservable j X*outsideU A rho j=placedFinite A rho j X := by
  rw [outsideU,column_reindex_compression]
  change ((gamma A (j+2)*actualW rho)ᴴ*outsideObservable j X*(gamma A (j+2)*actualW rho)).submatrix
    (Equiv.prodComm b b) (Equiv.prodComm b b)=
    (postCongruence (krausMap (doubleKraus A j)) (actualW rho)
      (X.submatrix (Equiv.prodComm σ σ) (Equiv.prodComm σ σ))).submatrix
        (Equiv.prodComm b b) (Equiv.prodComm b b)
  congr 1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (actualW rho)ᴴ*((gamma A (j+2))ᴴ*outsideObservable j X*gamma A (j+2))*actualW rho := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [outsideObservable,double_gamma_compression];rfl

theorem finite_outside_state_psd (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (tau : Matrix (b×b) (b×b) ℂ) (htau : tau.PosSemidef) :
    (outsideU A rho j*tau*(outsideU A rho j)ᴴ).PosSemidef := htau.mul_mul_conjTranspose_same _

theorem finite_outside_state_pairing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (tau : Matrix (b×b) (b×b) ℂ) (X : Matrix (σ×σ) (σ×σ) ℂ) :
    (outsideU A rho j*tau*(outsideU A rho j)ᴴ*outsideObservable j X).trace=
      (tau*placedFinite A rho j X).trace := by
  rw [← finite_outside_compression]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (outsideU A rho j)
    (tau*(outsideU A rho j)ᴴ*outsideObservable j X)

theorem finite_outside_normalized_state (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (tau : Matrix (b×b) (b×b) ℂ) (htau : tau.PosSemidef)
    (X : Matrix (σ×σ) (σ×σ) ℂ) (hE : 0<(tau*placedFinite A rho j X).trace.re) :
    let C := outsideU A rho j*tau*(outsideU A rho j)ᴴ
    0<C.trace.re ∧ (normalizedDensity C).PosSemidef ∧ (normalizedDensity C).trace=1 := by
  let C := outsideU A rho j*tau*(outsideU A rho j)ᴴ
  have hC := finite_outside_state_psd A rho j tau htau
  have hne : C≠0 := by
    intro hz
    have he := congrArg Complex.re (finite_outside_state_pairing A rho j tau X)
    change (C*outsideObservable j X).trace.re=_ at he
    rw [hz,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at he
    linarith
  exact ⟨psd_trace_re_pos C hC hne,normalized_psd_trace C hC hne⟩

#print axioms outside_gamma_split
#print axioms double_gamma_compression
#print axioms column_reindex_compression
#print axioms finite_outside_compression
#print axioms finite_outside_state_psd
#print axioms finite_outside_state_pairing
#print axioms finite_outside_normalized_state
end B22Continuation.MPSFiniteOutsidePhysical
