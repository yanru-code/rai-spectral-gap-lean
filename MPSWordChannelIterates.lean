import MPSWordCPMinorization
import MPSFixedPointFaithfulness

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSWordChannelIterates
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSWordCPMinorization
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def dualEnd (A : σ → Matrix b b ℂ) : Module.End ℂ (Matrix b b ℂ) where
  toFun := dualTransfer A
  map_add' X Y := by simp [dualTransfer,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp [dualTransfer,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

theorem wordChannel_apply (A : σ → Matrix b b ℂ) (n : ℕ) (X : Matrix b b ℂ) :
    wordChannel A n X=∑ w : Word σ n, (wordProduct A w)ᴴ*X*wordProduct A w := rfl

theorem wordChannel_step (A : σ → Matrix b b ℂ) (n : ℕ) (X : Matrix b b ℂ) :
    wordChannel A (n+1) X=wordChannel A n (dualTransfer A X) := by
  rw [wordChannel_apply,wordChannel_apply]
  rw [← (firstSplit n).symm.sum_comp (fun w : Word σ (n+1) => (wordProduct A w)ᴴ*X*wordProduct A w)]
  simp only [Fintype.sum_prod_type,firstSplit_symm,wordProduct_cons,Matrix.conjTranspose_mul,
    dualTransfer,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

theorem wordChannel_zero (A : σ → Matrix b b ℂ) : wordChannel A 0=LinearMap.id := by
  ext X
  simp [wordChannel_apply,wordProduct,Word,List.ofFn_zero]

theorem wordChannel_eq_pow (A : σ → Matrix b b ℂ) (n : ℕ) : wordChannel A n=(dualEnd A)^n := by
  induction n with
  | zero => exact wordChannel_zero A
  | succ n ih =>
    ext X
    rw [wordChannel_step,ih,pow_succ]
    rfl

theorem wordChannel_add (A : σ → Matrix b b ℂ) (r s : ℕ) :
    wordChannel A (r+s)=(wordChannel A r).comp (wordChannel A s) := by
  rw [wordChannel_eq_pow,wordChannel_eq_pow,wordChannel_eq_pow,pow_add]
  rfl

theorem wordChannel_mul (A : σ → Matrix b b ℂ) (r m : ℕ) :
    wordChannel A (r*m)=(wordChannel A r)^m := by simp only [wordChannel_eq_pow,pow_mul]

theorem dualTransfer_trace (A : σ → Matrix b b ℂ) (hu : (∑ a, A a*(A a)ᴴ)=1) (X : Matrix b b ℂ) :
    (dualTransfer A X).trace=X.trace := by
  have he : ∀ a, ((A a)ᴴ*X*A a).trace=(X*(A a*(A a)ᴴ)).trace := by
    intro a
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A a)ᴴ (X*A a)
  rw [dualTransfer,Matrix.trace_sum]
  simp_rw [he]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,hu,Matrix.mul_one]

theorem wordChannel_trace (A : σ → Matrix b b ℂ) (hu : (∑ a, A a*(A a)ᴴ)=1) (n : ℕ) (X : Matrix b b ℂ) :
    (wordChannel A n X).trace=X.trace := by
  induction n generalizing X with
  | zero => rw [wordChannel_zero]; rfl
  | succ n ih => rw [wordChannel_step,ih,dualTransfer_trace A hu]

theorem wordChannel_stationary (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hf : dualTransfer A rho=rho) (n : ℕ) : wordChannel A n rho=rho := by
  induction n with
  | zero => rw [wordChannel_zero]; rfl
  | succ n ih => rw [wordChannel_step,hf,ih]

theorem replacement_idempotent (rho : Matrix b b ℂ) (ht : rho.trace=1) :
    (replacement rho).comp (replacement rho)=replacement rho := by
  ext X
  simp [LinearMap.comp_apply,replacement_apply,Matrix.trace_smul,ht]

theorem word_comp_replacement (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hf : dualTransfer A rho=rho) (n : ℕ) :
    (wordChannel A n).comp (replacement rho)=replacement rho := by
  ext X
  rw [LinearMap.comp_apply,replacement_apply,map_smul,wordChannel_stationary A rho hf]

theorem replacement_comp_word (A : σ → Matrix b b ℂ) (hu : (∑ a, A a*(A a)ᴴ)=1)
    (rho : Matrix b b ℂ) (n : ℕ) :
    (replacement rho).comp (wordChannel A n)=replacement rho := by
  ext X
  rw [LinearMap.comp_apply,replacement_apply,replacement_apply,wordChannel_trace A hu]

#print axioms wordChannel_step
#print axioms wordChannel_eq_pow
#print axioms wordChannel_add
#print axioms wordChannel_mul
#print axioms wordChannel_trace
#print axioms wordChannel_stationary
#print axioms replacement_idempotent
#print axioms word_comp_replacement
#print axioms replacement_comp_word
end B22Continuation.MPSWordChannelIterates
