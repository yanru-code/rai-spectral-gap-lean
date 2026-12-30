import MPSFiniteOutsidePhysical

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker
set_option maxHeartbeats 170000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteCorePhysical
open B22Continuation.MPSWordNesting B22Continuation.MPSFiniteOutsidePhysical
open B22Continuation.MPSFinitePlacedEndpoint B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSArbitraryCoreCPCompression B22Continuation.MPSNormalizedBuffer
variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
  [Fintype κ] [DecidableEq κ]

def coreOutsideEquiv (j : ℕ) : (κ×Word σ (j+2)) ≃ ((κ×(σ×σ))×Word σ j) :=
  ((Equiv.prodCongr (Equiv.refl κ) (outsideSplit j)).trans
    (Equiv.prodCongr (Equiv.refl κ) (Equiv.prodCongr (Equiv.prodComm σ σ) (Equiv.refl (Word σ j))))).trans
      (Equiv.prodAssoc κ (σ×σ) (Word σ j)).symm

def coreObservable (j : ℕ) (X : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) :=
  (X ⊗ₖ (1 : Matrix (Word σ j) (Word σ j) ℂ)).submatrix (coreOutsideEquiv j) (coreOutsideEquiv j)

def coreU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ) :=
  (1 : Matrix κ κ ℂ) ⊗ₖ outsideU A rho j

theorem core_observable_basis (j : ℕ) (C : Matrix κ κ ℂ) (X : Matrix (σ×σ) (σ×σ) ℂ) :
    coreObservable j (C ⊗ₖ X)=C ⊗ₖ outsideObservable j X := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp only [coreObservable,coreOutsideEquiv,outsideObservable,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Equiv.refl_apply,
    Equiv.prodAssoc_symm_apply,Equiv.prodComm_apply,Prod.map_apply]
  rcases heU : outsideSplit j u with ⟨sp,w⟩
  rcases heV : outsideSplit j v with ⟨tq,z⟩
  simp only [heU,heV,Prod.map_apply,Equiv.prodComm_apply,Equiv.refl_apply]
  change C a b*X sp.swap tq.swap*(1 : Matrix (Word σ j) (Word σ j) ℂ) w z=
    C a b*(X sp.swap tq.swap*(1 : Matrix (Word σ j) (Word σ j) ℂ) w z)
  exact mul_assoc _ _ _

theorem core_observable_sum {v : Type*} [Fintype v] (j : ℕ)
    (X : v → Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) :
    coreObservable j (∑ i,X i)=∑ i,coreObservable j (X i) := by
  ext a b
  simp [coreObservable,Matrix.kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem core_observable_mul (j : ℕ) (X Y : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) :
    coreObservable j (X*Y)=coreObservable j X*coreObservable j Y := by
  rw [coreObservable,coreObservable,coreObservable,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem amplify_basis (F : Matrix (σ×σ) (σ×σ) ℂ →ₗ[ℂ] Matrix (b×b) (b×b) ℂ)
    (C : Matrix κ κ ℂ) (X : Matrix (σ×σ) (σ×σ) ℂ) :
    amplify F (C ⊗ₖ X)=C ⊗ₖ F X := by
  ext ⟨a,s⟩ ⟨d,t⟩
  have hs : (C ⊗ₖ X).submatrix (fun c => (a,c)) (fun c => (d,c))=C a d • X := rfl
  change F ((C ⊗ₖ X).submatrix (fun c => (a,c)) (fun c => (d,c))) s t=_
  rw [hs,map_smul]
  rfl

theorem core_basis_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (C : Matrix κ κ ℂ) (X : Matrix (σ×σ) (σ×σ) ℂ) :
    (coreU A rho j)ᴴ*(C ⊗ₖ outsideObservable j X)*coreU A rho j=C ⊗ₖ placedFinite A rho j X := by
  rw [coreU,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    finite_outside_compression]

/-- Arbitrary entangled core; no dimension factor, separability, unital
finite channel, or normalization assumption. -/
theorem finite_core_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j : ℕ)
    (X : Matrix (κ×(σ×σ)) (κ×(σ×σ)) ℂ) :
    (coreU A rho j)ᴴ*coreObservable j X*coreU A rho j=amplify (placedFinite A rho j) X := by
  conv_lhs => rw [core_block_decomposition X]
  simp only [core_observable_sum,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [core_observable_basis,core_basis_compression]
  conv_rhs => rw [core_block_decomposition X]
  simp only [amplify_sum,amplify_basis]

def physicalU (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j k : ℕ) :=
  (coreU (κ:=Word σ k) A rho j).submatrix (Fin.appendEquiv k (j+2)).symm id

def physicalObservable (j k : ℕ) (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :=
  (coreObservable j X).submatrix (Fin.appendEquiv k (j+2)).symm (Fin.appendEquiv k (j+2)).symm

theorem finite_physical_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j k : ℕ)
    (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    (physicalU A rho j k)ᴴ*physicalObservable j k X*physicalU A rho j k=
      amplify (placedFinite A rho j) X := by
  rw [physicalU,physicalObservable,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  exact finite_core_compression A rho j X

theorem finite_physical_state_pairing (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (j k : ℕ)
    (tau : Matrix (Word σ k×(b×b)) (Word σ k×(b×b)) ℂ)
    (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    (physicalU A rho j k*tau*(physicalU A rho j k)ᴴ*physicalObservable j k X).trace=
      (tau*amplify (placedFinite A rho j) X).trace := by
  rw [← finite_physical_compression]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (physicalU A rho j k)
    (tau*(physicalU A rho j k)ᴴ*physicalObservable j k X)

theorem physical_observable_square (j k : ℕ) (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    physicalObservable j k (X*X)=physicalObservable j k X*physicalObservable j k X := by
  simp only [physicalObservable,core_observable_mul,Matrix.submatrix_mul_equiv]

#print axioms core_observable_basis
#print axioms core_observable_sum
#print axioms core_observable_mul
#print axioms amplify_basis
#print axioms core_basis_compression
#print axioms finite_core_compression
#print axioms finite_physical_compression
#print axioms finite_physical_state_pairing
#print axioms physical_observable_square
end B22Continuation.MPSFiniteCorePhysical
