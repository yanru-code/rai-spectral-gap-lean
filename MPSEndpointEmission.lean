import MPSCommonLimitEnergyOrder
import MPSPurificationNorms

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 140000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSEndpointEmission
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWhitenedLimitForms B22Continuation.MPSLimitChannelForms
open B22Continuation.MPSCommonLimitIdentification B22Continuation.MPSFiniteChoiAmplification
variable {b e : Type*} [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]

def emissionStack (K : e → Matrix b b ℂ) : Matrix (e×b) b ℂ := fun p q => K p.1 p.2 q

def emissionChannel (K : e → Matrix b b ℂ) : Matrix e e ℂ →ₗ[ℂ] Matrix b b ℂ where
  toFun X := (emissionStack K)ᴴ*(X ⊗ₖ (1 : Matrix b b ℂ))*emissionStack K
  map_add' X Y := by
    simp only [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]
    rfl

theorem emissionChannel_single (K : e → Matrix b b ℂ) (s t : e) :
    emissionChannel K (Matrix.single s t 1)=(K s)ᴴ*K t := by
  ext a c
  simp [emissionChannel,emissionStack,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Matrix.single,Matrix.of_apply,
    Fintype.sum_prod_type,apply_ite,ite_and]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def leftEmission (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s : σ) :=
  CFC.sqrt rho*A s*invRoot rho

def endpointEmission (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (p : σ×σ) :=
  (A p.2)ᵀ ⊗ₖ leftEmission A rho p.1

theorem leftEmission_gram (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (s t : σ) :
    (leftEmission A rho s)ᴴ*leftEmission A rho t=rWhiteCoeff A rho s t := by
  have hs : (CFC.sqrt rho)ᴴ=CFC.sqrt rho :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)).isHermitian.eq
  calc
    _ = (invRoot rho)ᴴ*(A s)ᴴ*(CFC.sqrt rho*CFC.sqrt rho)*A t*invRoot rho := by
      simp only [leftEmission,Matrix.conjTranspose_mul,hs,Matrix.mul_assoc]
    _ = _ := by
      rw [CFC.sqrt_mul_sqrt_self rho hrho.nonneg]
      simp only [rWhiteCoeff,rCoeff,Matrix.mul_assoc]

theorem endpointEmission_gram (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (s p t q : σ) :
    (endpointEmission A rho (s,p))ᴴ*endpointEmission A rho (t,q)=
      lCoeff A p q ⊗ₖ rWhiteCoeff A rho s t := by
  rw [endpointEmission,endpointEmission,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,leftEmission_gram A rho hrho]
  congr 1
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul]
  rfl

theorem emissionChannel_placedDouble (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (X : Matrix (σ×σ) (σ×σ) ℂ) :
    emissionChannel (endpointEmission A rho) X=
      (placedDouble A rho X).submatrix (Equiv.prodComm b b) (Equiv.prodComm b b) := by
  have he (s p t q : σ) : emissionChannel (endpointEmission A rho) (Matrix.single (s,p) (t,q) 1)=
      (placedDouble A rho (Matrix.single (s,p) (t,q) 1)).submatrix (Equiv.prodComm b b) (Equiv.prodComm b b) := by
    rw [emissionChannel_single,endpointEmission_gram A rho hrho.posSemidef,
      placed_double_single A rho hrho,swap_kronecker]
  rw [evaluation_sum (emissionChannel (endpointEmission A rho)) X,evaluation_sum (placedDouble A rho) X]
  ext a c
  simp only [Matrix.sum_apply,Matrix.smul_apply,Matrix.submatrix_apply]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  rw [he s.1 s.2 t.1 t.2]
  rfl

#print axioms emissionChannel_single
#print axioms leftEmission_gram
#print axioms endpointEmission_gram
#print axioms emissionChannel_placedDouble
end B22Continuation.MPSEndpointEmission
