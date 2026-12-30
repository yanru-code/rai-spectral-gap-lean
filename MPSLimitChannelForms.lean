import MPSPhysicalConcatenation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSLimitChannelForms
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSDoubleEndpointChoi
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSWhiteningTensorFormula
open B22Continuation.MPSCanonicalWhitening
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem choi_injective : Function.Injective
    (choi : (Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) → Matrix (m×n) (m×n) ℂ) := by
  intro F G h
  have hm : ∀ i j, F (Matrix.single i j 1)=G (Matrix.single i j 1) := by
    intro i j
    ext a b
    exact congrFun (congrFun h (i,a)) (j,b)
  apply LinearMap.ext
  intro X
  rw [evaluation_sum F X,evaluation_sum G X]
  simp_rw [hm]

theorem limit_post (B : Matrix (m×n) n ℂ) (S W : Matrix n n ℂ) :
    limitMap (((1 : Matrix m m ℂ) ⊗ₖ Wᴴ)*B) S=postCongruence (limitMap B S) W := by
  apply choi_injective
  simp only [choi_postCongruence,limitMap,choi_fromChoi,Matrix.conjTranspose_mul,Matrix.mul_assoc]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def lCoeff (A : σ → Matrix b b ℂ) (s t : σ) := (A t*(A s)ᴴ)ᵀ
def rCoeff (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s t : σ) := (A s)ᴴ*rho*A t

theorem raw_left_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s t : σ) :
    limitMap (leftB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) (Matrix.single s t 1)=lCoeff A s t ⊗ₖ rho := by
  ext ⟨a,bv⟩ ⟨c,dv⟩
  change choi (limitMap (leftB A) ((1 : Matrix b b ℂ) ⊗ₖ rho)) (s,(a,bv)) (t,(c,dv))=_
  rw [limitMap,choi_fromChoi]
  simp [leftB,lCoeff,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,apply_ite,Finset.sum_mul,Finset.mul_sum,
    mul_comm,mul_left_comm,mul_assoc]

theorem raw_right_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s t : σ) :
    limitMap (rightB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) (Matrix.single s t 1)=
      (1 : Matrix b b ℂ) ⊗ₖ rCoeff A rho s t := by
  ext ⟨a,bv⟩ ⟨c,dv⟩
  change choi (limitMap (rightB A) ((1 : Matrix b b ℂ) ⊗ₖ rho)) (s,(a,bv)) (t,(c,dv))=_
  rw [limitMap,choi_fromChoi]
  by_cases hac : a=c
  · subst c
    simp [rightB,rCoeff,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,apply_ite,Finset.sum_mul,Finset.mul_sum,
      mul_comm,mul_left_comm,mul_assoc]
    exact Finset.sum_comm
  · simp [rightB,rCoeff,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fintype.sum_prod_type,apply_ite,Finset.sum_mul,Finset.mul_sum,hac,Ne.symm hac]

theorem raw_double_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s p t q : σ) :
    limitMap (doubleB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) (Matrix.single (s,p) (t,q) 1)=
      lCoeff A s t ⊗ₖ rCoeff A rho p q := by
  have hperm : ∀ f : b → b → b → ℂ, (∑ u, ∑ v, ∑ x, f u v x)=(∑ x, ∑ v, ∑ u, f u v x) := by
    intro f
    calc
      _ = (∑ v, ∑ u, ∑ x, f u v x) := Finset.sum_comm
      _ = (∑ v, ∑ x, ∑ u, f u v x) := Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  ext ⟨a,bv⟩ ⟨c,dv⟩
  change choi (limitMap (doubleB A) ((1 : Matrix b b ℂ) ⊗ₖ rho)) ((s,p),(a,bv)) ((t,q),(c,dv))=_
  rw [limitMap,choi_fromChoi]
  simp [doubleB,lCoeff,rCoeff,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Matrix.one_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,
    mul_comm,mul_left_comm,mul_assoc]

  exact hperm _

#print axioms choi_injective
#print axioms limit_post
#print axioms raw_left_single
#print axioms raw_right_single
#print axioms raw_double_single
end B22Continuation.MPSLimitChannelForms
