import MPSPhysicalFilteredPullback
import MPSPurificationNorms

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSWhiteningTensorFormula
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWordEndpointChoi
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem sqrt_virtual_tensor (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) :
    CFC.sqrt ((1 : Matrix b b ℂ) ⊗ₖ rho)=(1 : Matrix b b ℂ) ⊗ₖ CFC.sqrt rho := by
  apply CFC.sqrt_unique
  · rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,CFC.sqrt_mul_sqrt_self rho hrho.nonneg]
  · exact (Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho))).nonneg

theorem actualW_tensor (rho : Matrix b b ℂ) (hrho : rho.PosDef) :
    actualW rho=(1 : Matrix b b ℂ) ⊗ₖ invRoot rho := by
  rw [actualW,invRoot,sqrt_virtual_tensor rho hrho.posSemidef]
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hu : IsUnit (CFC.sqrt rho) := (CFC.isUnit_sqrt_iff rho hrho.posSemidef.nonneg).mpr hrho.isUnit
  have hi := Matrix.nonsing_inv_mul (CFC.sqrt rho) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rw [invRoot,hi,Matrix.one_kronecker_one]

theorem actualU_entry (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (j : ℕ) (w : Word σ j) (a d : b) :
    actualU A rho j w (a,d)=(wordProduct A w*invRoot rho) a d := by
  simp [actualU,actualW_tensor rho hrho,gamma,Matrix.mul_apply,
    Matrix.kronecker_apply,Matrix.one_apply,Fintype.sum_prod_type,apply_ite]

theorem wordProduct_append (A : σ → Matrix b b ℂ) {m n : ℕ}
    (u : Word σ m) (v : Word σ n) :
    wordProduct A (Fin.append u v)=wordProduct A u*wordProduct A v := by
  have he : (fun i => A (Fin.append u v i))=Fin.append (fun i => A (u i)) (fun i => A (v i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  simp only [wordProduct,he,List.ofFn_fin_append,List.prod_append]

#print axioms sqrt_virtual_tensor
#print axioms actualW_tensor
#print axioms actualU_entry
#print axioms wordProduct_append
end B22Continuation.MPSWhiteningTensorFormula
