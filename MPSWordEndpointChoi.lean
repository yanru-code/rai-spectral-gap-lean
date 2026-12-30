import MPSFiniteChoiAmplification
import MPSWordNesting

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSWordEndpointChoi
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSWordNesting
variable {m n q : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype q] [DecidableEq q]

def krausMap (K : q → Matrix m n ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := ∑ w, (K w)ᴴ*X*K w
  map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]; rfl

def stack (K : q → Matrix m n ℂ) : Matrix q (m×n) ℂ := fun w ia => K w ia.1 ia.2

theorem choi_kraus (K : q → Matrix m n ℂ) : choi (krausMap K)=(stack K)ᴴ*stack K := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [choi,krausMap,stack,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
    Matrix.single,Matrix.of_apply,apply_ite,ite_and,Finset.sum_mul,Finset.mul_sum]

variable {p : Type*} [Fintype p] [DecidableEq p]
def postCongruence (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (V : Matrix n p ℂ) :
    Matrix m m ℂ →ₗ[ℂ] Matrix p p ℂ where
  toFun X := Vᴴ*phi X*V
  map_add' X Y := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' c X := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

/-- General complex/rectangular whitening; no diagonal-rho assumption. -/
theorem choi_postCongruence (phi : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (V : Matrix n p ℂ) :
    choi (postCongruence phi V)=((1 : Matrix m m ℂ) ⊗ₖ Vᴴ)*choi phi*
      ((1 : Matrix m m ℂ) ⊗ₖ Vᴴ)ᴴ := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [choi,postCongruence,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite,
    Finset.sum_mul,Finset.mul_sum]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Manuscript Gamma uses (a,b); the older boundaryMatrix uses (b,a). -/
def gamma (A : σ → Matrix b b ℂ) (j : ℕ) : Matrix (Word σ j) (b×b) ℂ :=
  fun w ab => wordProduct A w ab.1 ab.2
def wordGram (A : σ → Matrix b b ℂ) (j : ℕ) := (gamma A j)ᴴ*gamma A j

def leftKraus (A : σ → Matrix b b ℂ) (j : ℕ) (w : Word σ j) : Matrix σ (b×b) ℂ :=
  fun s ab => wordProduct A (Fin.cons s w) ab.1 ab.2
def rightKraus (A : σ → Matrix b b ℂ) (j : ℕ) (w : Word σ j) : Matrix σ (b×b) ℂ :=
  fun s ab => wordProduct A (Fin.snoc w s) ab.1 ab.2
def leftB (A : σ → Matrix b b ℂ) : Matrix (σ×(b×b)) (b×b) ℂ :=
  fun sab uv => if uv.2=sab.2.2 then star (A sab.1 sab.2.1 uv.1) else 0
def rightB (A : σ → Matrix b b ℂ) : Matrix (σ×(b×b)) (b×b) ℂ :=
  fun sab uv => if uv.1=sab.2.1 then star (A sab.1 uv.2 sab.2.2) else 0

theorem left_stack_factor (A : σ → Matrix b b ℂ) (j : ℕ) :
    stack (leftKraus A j)=gamma A j*(leftB A)ᴴ := by
  ext w ⟨s,a,b⟩
  simp [stack,leftKraus,gamma,leftB,wordProduct_cons,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,apply_ite,mul_comm]

theorem right_stack_factor (A : σ → Matrix b b ℂ) (j : ℕ) :
    stack (rightKraus A j)=gamma A j*(rightB A)ᴴ := by
  ext w ⟨s,a,b⟩
  simp [stack,rightKraus,gamma,rightB,wordProduct_snoc,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,apply_ite]

theorem left_choi_congruence (A : σ → Matrix b b ℂ) (j : ℕ) :
    choi (krausMap (leftKraus A j))=leftB A*wordGram A j*(leftB A)ᴴ := by
  rw [choi_kraus,left_stack_factor,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [wordGram,Matrix.mul_assoc]

theorem right_choi_congruence (A : σ → Matrix b b ℂ) (j : ℕ) :
    choi (krausMap (rightKraus A j))=rightB A*wordGram A j*(rightB A)ᴴ := by
  rw [choi_kraus,right_stack_factor,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  simp only [wordGram,Matrix.mul_assoc]

#print axioms choi_kraus
#print axioms choi_postCongruence
#print axioms left_stack_factor
#print axioms right_stack_factor
#print axioms left_choi_congruence
#print axioms right_choi_congruence
end B22Continuation.MPSWordEndpointChoi
