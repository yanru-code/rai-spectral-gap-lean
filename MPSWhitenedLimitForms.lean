import MPSLimitChannelForms

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSWhitenedLimitForms
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSDoubleEndpointChoi
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSWhiteningTensorFormula
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSLimitChannelForms
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def endpointLimit (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (first : Bool) :=
  limitMap (endpointB A first (actualW rho)) ((1 : Matrix b b ℂ) ⊗ₖ rho)
def doubleLimit (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) :=
  limitMap (doubleWhiteB A (actualW rho)) ((1 : Matrix b b ℂ) ⊗ₖ rho)
def rWhiteCoeff (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s t : σ) :=
  (invRoot rho)ᴴ*rCoeff A rho s t*invRoot rho

theorem left_limit_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (s t : σ) :
    endpointLimit A rho true (Matrix.single s t 1)=lCoeff A s t ⊗ₖ (1 : Matrix b b ℂ) := by
  change limitMap (((1 : Matrix σ σ ℂ) ⊗ₖ (actualW rho)ᴴ)*leftB A)
    ((1 : Matrix b b ℂ) ⊗ₖ rho) _=_
  rw [limit_post]
  change (actualW rho)ᴴ*limitMap (leftB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) _*actualW rho=_
  rw [raw_left_single,actualW_tensor rho hrho,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    (invRoot_properties rho hrho).2.2]

theorem right_limit_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (s t : σ) :
    endpointLimit A rho false (Matrix.single s t 1)=(1 : Matrix b b ℂ) ⊗ₖ rWhiteCoeff A rho s t := by
  change limitMap (((1 : Matrix σ σ ℂ) ⊗ₖ (actualW rho)ᴴ)*rightB A)
    ((1 : Matrix b b ℂ) ⊗ₖ rho) _=_
  rw [limit_post]
  change (actualW rho)ᴴ*limitMap (rightB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) _*actualW rho=_
  rw [raw_right_single,actualW_tensor rho hrho,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  simp only [Matrix.one_mul,rWhiteCoeff]

theorem double_limit_single (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (s p t q : σ) :
    doubleLimit A rho (Matrix.single (s,p) (t,q) 1)=lCoeff A s t ⊗ₖ rWhiteCoeff A rho p q := by
  change limitMap (((1 : Matrix (σ×σ) (σ×σ) ℂ) ⊗ₖ (actualW rho)ᴴ)*doubleB A)
    ((1 : Matrix b b ℂ) ⊗ₖ rho) _=_
  rw [limit_post]
  change (actualW rho)ᴴ*limitMap (doubleB A) ((1 : Matrix b b ℂ) ⊗ₖ rho) _*actualW rho=_
  rw [raw_double_single,actualW_tensor rho hrho,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rfl

#print axioms left_limit_single
#print axioms right_limit_single
#print axioms double_limit_single
end B22Continuation.MPSWhitenedLimitForms
