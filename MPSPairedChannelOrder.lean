import MPSActualWordGramMixing
import MPSDoubleEndpointChoi

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPairedChannelOrder
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSRelativeChoiOrder
open B22Continuation.MPSWordEndpointChoi
variable {m n p q w v k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [Fintype w] [DecidableEq w] [Fintype v] [DecidableEq v]
    [Fintype k] [DecidableEq k]

/-- Exact input-first Choi permutation: ((i,j),(a,b)) ↦ ((i,a),(j,b)). -/
def pairIndex : ((m×p)×(n×q)) ≃ ((m×n)×(p×q)) where
  toFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  invFun x := ((x.1.1,x.2.1),(x.1.2,x.2.2))
  left_inv x := by rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv x := by rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

def tensorChannel (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (G : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :=
  fromChoi ((choi F ⊗ₖ choi G).submatrix pairIndex pairIndex)

theorem choi_tensorChannel (F : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (G : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) :
    choi (tensorChannel F G)=(choi F ⊗ₖ choi G).submatrix pairIndex pairIndex :=
  choi_fromChoi _

/-- Actual independent Kraus sums have precisely this tensor Choi convention. -/
theorem choi_tensor_kraus (K : w → Matrix m n ℂ) (L : v → Matrix p q ℂ) :
    choi (krausMap (fun z : w×v => K z.1 ⊗ₖ L z.2))=
      (choi (krausMap K) ⊗ₖ choi (krausMap L)).submatrix pairIndex pairIndex := by
  rw [choi_kraus,choi_kraus,choi_kraus]
  ext ⟨⟨a,c⟩,⟨b,d⟩⟩ ⟨⟨e,g⟩,⟨f,h⟩⟩
  simp [stack,pairIndex,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  exact Finset.sum_comm

/-- Product CP lower order has the squared coefficient, with no dimension loss. -/
theorem tensor_relative_lower (A A0 : Matrix m m ℂ) (B B0 : Matrix p p ℂ)
    (c : ℝ) (hc : 0≤c) (hA0 : A0.PosSemidef) (hB : B.PosSemidef)
    (hA : (A-c • A0).PosSemidef) (hB0 : (B-c • B0).PosSemidef) :
    (A ⊗ₖ B-c^2 • (A0 ⊗ₖ B0)).PosSemidef := by
  have hp := (hA.kronecker hB).add ((hA0.kronecker hB0).smul hc)
  have he : (A-c • A0) ⊗ₖ B+c • (A0 ⊗ₖ (B-c • B0))=
      A ⊗ₖ B-c^2 • (A0 ⊗ₖ B0) := by
    ext ⟨i,j⟩ ⟨u,v⟩
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.kronecker_apply,Complex.real_smul]
    push_cast
    ring
  rwa [he] at hp

theorem paired_core_lower (F F0 : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (G G0 : Matrix p p ℂ →ₗ[ℂ] Matrix q q ℂ) (c : ℝ) (hc : 0≤c)
    (hF0 : (choi F0).PosSemidef) (hG : (choi G).PosSemidef)
    (hF : (choi F-c • choi F0).PosSemidef) (hG0 : (choi G-c • choi G0).PosSemidef)
    (X : Matrix (k×(m×p)) (k×(m×p)) ℂ) (hX : X.PosSemidef) :
    (amplify (tensorChannel F G) X-c^2 • amplify (tensorChannel F0 G0) X).PosSemidef := by
  apply amplified_relative_order _ _ _ _ X hX
  rw [choi_tensorChannel,choi_tensorChannel]
  have hp := (tensor_relative_lower _ _ _ _ c hc hF0 hG hF hG0).submatrix
    (pairIndex (m:=m) (n:=n) (p:=p) (q:=q))
  exact hp

#print axioms choi_tensorChannel
#print axioms choi_tensor_kraus
#print axioms tensor_relative_lower
#print axioms paired_core_lower
end B22Continuation.MPSPairedChannelOrder
