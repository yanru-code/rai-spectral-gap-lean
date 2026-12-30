import MPSRelativeChoiOrder

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSDoubleEndpointChoi
open B22Continuation.MPSWordNesting B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
variable {σ b k : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
    [Fintype k] [DecidableEq k]

/-- Interior length j, total physical outside length j+2. -/
def doubleKraus (A : σ → Matrix b b ℂ) (j : ℕ) (w : Word σ j) : Matrix (σ×σ) (b×b) ℂ :=
  fun sp ab => wordProduct A (Fin.cons sp.1 (Fin.snoc w sp.2)) ab.1 ab.2
def doubleB (A : σ → Matrix b b ℂ) : Matrix ((σ×σ)×(b×b)) (b×b) ℂ :=
  fun spab uv => star (A spab.1.1 spab.2.1 uv.1)*star (A spab.1.2 uv.2 spab.2.2)

theorem double_stack_factor (A : σ → Matrix b b ℂ) (j : ℕ) :
    stack (doubleKraus A j)=gamma A j*(doubleB A)ᴴ := by
  ext w ⟨⟨s,p⟩,a,c⟩
  simp [stack,doubleKraus,gamma,doubleB,wordProduct_cons,wordProduct_snoc,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem double_choi_congruence (A : σ → Matrix b b ℂ) (j : ℕ) :
    choi (krausMap (doubleKraus A j))=doubleB A*wordGram A j*(doubleB A)ᴴ := by
  rw [choi_kraus,double_stack_factor,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [wordGram,Matrix.mul_assoc]

def doubleWhiteB (A : σ → Matrix b b ℂ) (W : Matrix (b×b) (b×b) ℂ) :=
  ((1 : Matrix (σ×σ) (σ×σ) ℂ) ⊗ₖ Wᴴ)*doubleB A

theorem double_whitened_congruence (A : σ → Matrix b b ℂ) (j : ℕ) (W : Matrix (b×b) (b×b) ℂ) :
    choi (postCongruence (krausMap (doubleKraus A j)) W)=
      doubleWhiteB A W*wordGram A j*(doubleWhiteB A W)ᴴ := by
  rw [choi_postCongruence,double_choi_congruence]
  simp only [doubleWhiteB,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem double_core_relative_bounds (A : σ → Matrix b b ℂ) (j : ℕ)
    (W S : Matrix (b×b) (b×b) ℂ) (eta : ℝ)
    (hl : (wordGram A j-(1-eta) • S).PosSemidef)
    (hu : ((1+eta) • S-wordGram A j).PosSemidef)
    (X : Matrix (k×(σ×σ)) (k×(σ×σ)) ℂ) (hX : X.PosSemidef) :
    (amplify (postCongruence (krausMap (doubleKraus A j)) W) X-
      (1-eta) • amplify (limitMap (doubleWhiteB A W) S) X).PosSemidef ∧
    ((1+eta) • amplify (limitMap (doubleWhiteB A W) S) X-
      amplify (postCongruence (krausMap (doubleKraus A j)) W) X).PosSemidef :=
  common_gram_bounds _ _ _ _ (double_whitened_congruence A j W) eta hl hu X hX

#print axioms double_stack_factor
#print axioms double_choi_congruence
#print axioms double_whitened_congruence
#print axioms double_core_relative_bounds
end B22Continuation.MPSDoubleEndpointChoi
