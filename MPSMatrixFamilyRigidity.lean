import MPSWordSpan
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 120000
namespace B22Continuation.MPSMatrixFamilyRigidity
variable {ι b : Type*} [Fintype ι] [Fintype b] [DecidableEq b]

/-- Finite algebraic rigidity at a full matrix span. This is the precise
two-block relation needed after sliding a supported local auxiliary. -/
theorem full_span_intertwining_scalar (P B : ι → Matrix b b ℂ)
    (hspan : Submodule.span ℂ (Set.range P)=⊤)
    (hrel : ∀ i j,P i*B j=B i*P j) :
    ∃ c : ℂ,∀ i,B i=c • P i := by
  have hs (M : Matrix b b ℂ) : ∃ f : ι → ℂ,∑ i,f i • P i=M :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp (by rw [hspan];trivial)
  obtain ⟨f,hf⟩ := hs 1
  let X : Matrix b b ℂ := ∑ i,f i • B i
  have hright (j : ι) : B j=X*P j := by
    calc
      B j=(∑ i,f i • P i)*B j := by rw [hf,Matrix.one_mul]
      _=∑ i,f i • (B i*P j) := by simp only [Finset.sum_mul,Matrix.smul_mul,hrel]
      _=X*P j := by simp only [X,Finset.sum_mul,Matrix.smul_mul]
  have hleft (i : ι) : B i=P i*X := by
    calc
      B i=B i*(∑ j,f j • P j) := by rw [hf,Matrix.mul_one]
      _=∑ j,f j • (P i*B j) := by simp only [Matrix.mul_sum,Matrix.mul_smul,← hrel]
      _=P i*X := by simp only [X,Matrix.mul_sum,Matrix.mul_smul]
  have hcomm (M : Matrix b b ℂ) : M*X=X*M := by
    obtain ⟨g,rfl⟩ := hs M
    simp only [Finset.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← hleft,← hright]
  obtain ⟨c,hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr (fun i j => hcomm (Matrix.single i j 1))
  have hX : X=c • (1 : Matrix b b ℂ) := by
    rw [← hc]
    ext i j
    simp [Matrix.scalar_apply,Matrix.smul_apply,Matrix.one_apply,Matrix.diagonal_apply]
  refine ⟨c,?_⟩
  intro i
  rw [hright,hX,Matrix.smul_mul,Matrix.one_mul]

#print axioms full_span_intertwining_scalar
end B22Continuation.MPSMatrixFamilyRigidity
