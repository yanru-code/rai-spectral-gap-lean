
import PSDTraceSupport
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
namespace B22Continuation.MPSKroneckerPositivity
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
theorem left_identity (ι : Type*) [Fintype ι] [DecidableEq ι]
    {B : Matrix κ κ ℂ} (hB : B.PosSemidef) : ((1 : Matrix ι ι ℂ) ⊗ₖ B).PosSemidef := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  have hg := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix ι ι ℂ) ⊗ₖ X)
  simpa only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul] using hg
theorem right_identity (ι : Type*) [Fintype ι] [DecidableEq ι]
    {B : Matrix κ κ ℂ} (hB : B.PosSemidef) : (B ⊗ₖ (1 : Matrix ι ι ℂ)).PosSemidef := by
  obtain ⟨X,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  have hg := Matrix.posSemidef_conjTranspose_mul_self (X ⊗ₖ (1 : Matrix ι ι ℂ))
  simpa only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul] using hg
#print axioms left_identity
#print axioms right_identity
end B22Continuation.MPSKroneckerPositivity
