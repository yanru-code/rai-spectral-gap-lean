import MPSWhitenedLimitForms

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 250000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSLimitChannelForms
open B22Continuation.MPSWhitenedLimitForms B22Continuation.MPSActualEndpointMixing
open B22Continuation.MPSCanonicalWhitening
variable {m n p q : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem tensor_single (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (G : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (s t : m) (u v : p) :
    tensorChannel F G (Matrix.single (s,u) (t,v) 1)=
      F (Matrix.single s t 1) ⊗ₖ G (Matrix.single u v 1) := by
  ext ⟨a,c⟩ ⟨d,e⟩
  change choi (tensorChannel F G) ((s,u),(a,c)) ((t,v),(d,e))=_
  rw [choi_tensorChannel]
  rfl

theorem swap_kronecker (B : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (B ⊗ₖ C).submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)=C ⊗ₖ B := by
  ext ⟨a,c⟩ ⟨d,e⟩
  exact mul_comm _ _

variable {σ b k : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
    [Fintype k] [DecidableEq k]

def outerEmbed : Matrix (b×b) (b×b) ℂ →ₗ[ℂ] Matrix ((b×b)×(b×b)) ((b×b)×(b×b)) ℂ where
  toFun Z := fun i j => (1 : Matrix b b ℂ) i.1.1 j.1.1*
    Z (i.1.2,i.2.1) (j.1.2,j.2.1)*(1 : Matrix b b ℂ) i.2.2 j.2.2
  map_add' X Y := by
    ext i j
    change (1 : Matrix b b ℂ) i.1.1 j.1.1*(X (i.1.2,i.2.1) (j.1.2,j.2.1)+Y (i.1.2,i.2.1) (j.1.2,j.2.1))*(1 : Matrix b b ℂ) i.2.2 j.2.2=
      (1 : Matrix b b ℂ) i.1.1 j.1.1*X (i.1.2,i.2.1) (j.1.2,j.2.1)*(1 : Matrix b b ℂ) i.2.2 j.2.2+
      (1 : Matrix b b ℂ) i.1.1 j.1.1*Y (i.1.2,i.2.1) (j.1.2,j.2.1)*(1 : Matrix b b ℂ) i.2.2 j.2.2
    ring
  map_smul' c X := by
    ext i j
    change (1 : Matrix b b ℂ) i.1.1 j.1.1*(c*X (i.1.2,i.2.1) (j.1.2,j.2.1))*(1 : Matrix b b ℂ) i.2.2 j.2.2=
      c*((1 : Matrix b b ℂ) i.1.1 j.1.1*X (i.1.2,i.2.1) (j.1.2,j.2.1)*(1 : Matrix b b ℂ) i.2.2 j.2.2)
    ring

def placedDouble (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) :
    Matrix (σ×σ) (σ×σ) ℂ →ₗ[ℂ] Matrix (b×b) (b×b) ℂ :=
  (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodComm b b) (Equiv.prodComm b b)).toLinearMap.comp
    ((doubleLimit A rho).comp
      (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodComm σ σ) (Equiv.prodComm σ σ)).toLinearMap)

theorem placed_double_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (s p t q : σ) :
    placedDouble A rho (Matrix.single (s,p) (t,q) 1)=rWhiteCoeff A rho s t ⊗ₖ lCoeff A p q := by
  change (doubleLimit A rho ((Matrix.single (s,p) (t,q) 1).submatrix
    (Equiv.prodComm σ σ) (Equiv.prodComm σ σ))).submatrix (Equiv.prodComm b b) (Equiv.prodComm b b)=_
  rw [Matrix.submatrix_single_equiv,double_limit_single A rho hrho]
  exact swap_kronecker _ _

/-- The manuscript's two different output spaces are identified by the actual
physical swap, virtual (c,b)→(b,c) swap and outer I_a,I_d embedding. -/
theorem common_limit (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) :
    tensorChannel (endpointLimit A rho false) (endpointLimit A rho true)=
      outerEmbed.comp (placedDouble A rho) := by
  apply choi_injective
  ext ⟨⟨s,p⟩,⟨⟨a,bv⟩,⟨c,dv⟩⟩⟩ ⟨⟨t,q⟩,⟨⟨aa,bb⟩,⟨cc,dd⟩⟩⟩
  change (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true)
    (Matrix.single (s,p) (t,q) 1)) ((a,bv),(c,dv)) ((aa,bb),(cc,dd))=
    outerEmbed (placedDouble A rho (Matrix.single (s,p) (t,q) 1)) ((a,bv),(c,dv)) ((aa,bb),(cc,dd))
  rw [tensor_single,right_limit_single A rho hrho,left_limit_single A rho hrho,placed_double_single A rho hrho]
  change ((1 : Matrix b b ℂ) a aa*rWhiteCoeff A rho s t bv bb)*
      (lCoeff A p q c cc*(1 : Matrix b b ℂ) dv dd)=
    (1 : Matrix b b ℂ) a aa*(rWhiteCoeff A rho s t bv bb*lCoeff A p q c cc)*(1 : Matrix b b ℂ) dv dd
  ring

theorem common_limit_amplified (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ) :
    amplify (tensorChannel (endpointLimit A rho false) (endpointLimit A rho true)) X=
      amplify (outerEmbed.comp (placedDouble A rho)) X := by rw [common_limit A rho hrho]

#print axioms tensor_single
#print axioms swap_kronecker
#print axioms placed_double_single
#print axioms common_limit
#print axioms common_limit_amplified
end B22Continuation.MPSCommonLimitIdentification
