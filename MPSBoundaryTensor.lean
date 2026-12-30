
import MPSWordNesting
import QFaceBoundaryBounds

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
namespace B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSWordNesting B22Continuation.PSDTraceSupport
open B22Continuation.QFaceBoundaryBounds
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def firstSplit (n : ℕ) : Word σ (n+1) ≃ σ × Word σ n :=
  (Fin.consEquiv (fun _ : Fin (n+1) => σ)).symm
def lastSplit (n : ℕ) : Word σ (n+1) ≃ Word σ n × σ :=
  (Fin.snocEquiv (fun _ : Fin (n+1) => σ)).symm.trans (Equiv.prodComm _ _)

@[simp] theorem firstSplit_cons (n : ℕ) (a : σ) (w : Word σ n) :
    firstSplit n (Fin.cons a w) = (a,w) := by simp [firstSplit]
@[simp] theorem firstSplit_symm (n : ℕ) (a : σ) (w : Word σ n) :
    (firstSplit n).symm (a,w) = Fin.cons a w := rfl
@[simp] theorem lastSplit_snoc (n : ℕ) (w : Word σ n) (a : σ) :
    lastSplit n (Fin.snoc w a) = (w,a) := by simp [lastSplit]
@[simp] theorem lastSplit_symm (n : ℕ) (w : Word σ n) (a : σ) :
    (lastSplit n).symm (w,a) = Fin.snoc w a := rfl

def embedLeft {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ :=
  ((1 : Matrix σ σ ℂ) ⊗ₖ B).submatrix (firstSplit n) (firstSplit n)
def embedRight {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ :=
  (B ⊗ₖ (1 : Matrix σ σ ℂ)).submatrix (lastSplit n) (lastSplit n)

theorem trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (C : Matrix ι ι ℂ) : (C.submatrix e e).trace = C.trace := by
  exact e.sum_comp (fun i => C i i)

theorem unshuffle_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (C : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (C.submatrix e.symm e.symm * B).trace = (C * B.submatrix e e).trace := by
  calc
    _ = ((C * B.submatrix e e).submatrix e.symm e.symm).trace := by
      rw [← Matrix.submatrix_mul_equiv C (B.submatrix e e) e.symm e.symm e.symm]
      simp
    _ = _ := trace_submatrix_equiv e.symm _

def traceLeft {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    Matrix (Word σ n) (Word σ n) ℂ :=
  partialTraceLeft (C.submatrix (firstSplit n).symm (firstSplit n).symm)
def traceRight {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    Matrix (Word σ n) (Word σ n) ℂ :=
  partialTraceRight (C.submatrix (lastSplit n).symm (lastSplit n).symm)

theorem traceLeft_pairing {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (traceLeft C * B).trace = (C * embedLeft B).trace :=
  (partial_trace_left_pairing _ B).trans (unshuffle_pairing (firstSplit n) C _)

theorem traceRight_pairing {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (traceRight C * B).trace = (C * embedRight B).trace :=
  (partial_trace_right_pairing _ B).trans (unshuffle_pairing (lastSplit n) C _)

theorem embeddings_equal_trace {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (embedLeft B).trace = (embedRight B).trace := by
  rw [embedLeft,embedRight,trace_submatrix_equiv,trace_submatrix_equiv,
    Matrix.trace_kronecker,Matrix.trace_kronecker,mul_comm]

theorem embedLeft_hermitian {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ}
    (hB : B.IsHermitian) : (embedLeft B).IsHermitian := by
  have hk : ((1 : Matrix σ σ ℂ) ⊗ₖ B).IsHermitian := by
    change _ᴴ = _
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hB.eq]
  exact hk.submatrix _

theorem embedRight_hermitian {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ}
    (hB : B.IsHermitian) : (embedRight B).IsHermitian := by
  have hk : (B ⊗ₖ (1 : Matrix σ σ ℂ)).IsHermitian := by
    change _ᴴ = _
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,hB.eq]
  exact hk.submatrix _

theorem embedLeft_mulVec {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (v : EuclideanSpace ℂ (Word σ (n+1))) (a : σ) (w : Word σ n) :
    (embedLeft B *ᵥ v.ofLp) (Fin.cons a w) = (B *ᵥ (leftSlice a v).ofLp) w := by
  rw [embedLeft,Matrix.submatrix_mulVec_equiv]
  simp [Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,leftSlice]
  rw [Finset.sum_comm]
  simp

theorem embedRight_mulVec {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (v : EuclideanSpace ℂ (Word σ (n+1))) (w : Word σ n) (a : σ) :
    (embedRight B *ᵥ v.ofLp) (Fin.snoc w a) = (B *ᵥ (rightSlice a v).ofLp) w := by
  rw [embedRight,Matrix.submatrix_mulVec_equiv]
  simp [Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,rightSlice]

#print axioms firstSplit_cons
#print axioms lastSplit_snoc
#print axioms traceLeft_pairing
#print axioms traceRight_pairing
#print axioms embeddings_equal_trace
#print axioms embedLeft_hermitian
#print axioms embedRight_hermitian
#print axioms embedLeft_mulVec
#print axioms embedRight_mulVec
end B22Continuation.MPSBoundaryTensor
