
import MPSFaithfulDensity
import MPSCanonicalLowerBound
import MPSKroneckerPositivity

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSCanonicalDensity
open B22Continuation.MPSWordNesting B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSCanonicalLowerBound
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Virtual weight for the canonical transfer-matrix convention
rho_n(w,v)=Tr(rho A_w A_v^dagger). The transpose is essential. -/
def virtualWeight (rho : Matrix b b ℂ) : Matrix (b × b) (b × b) ℂ :=
  (1 : Matrix b b ℂ) ⊗ₖ rhoᵀ

theorem virtualWeight_posDef (rho : Matrix b b ℂ) (hrho : rho.PosDef) :
    (virtualWeight rho).PosDef := by
  obtain ⟨γ,hγ,hB⟩ := pd_lower_bound rhoᵀ hrho.transpose
  have hK := B22Continuation.MPSKroneckerPositivity.left_identity b hB
  have hsub : (1 : Matrix b b ℂ) ⊗ₖ (rhoᵀ - γ • (1 : Matrix b b ℂ)) =
      virtualWeight rho - γ • (1 : Matrix (b × b) (b × b) ℂ) := by
    rw [← Matrix.one_kronecker_one (m := b) (n := b)]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [virtualWeight,Matrix.kroneckerMap_apply,Matrix.sub_apply,Matrix.smul_apply,mul_sub,mul_smul_comm]
  rw [hsub] at hK
  have hI : (γ • (1 : Matrix (b × b) (b × b) ℂ)).PosDef := Matrix.PosDef.one.smul hγ
  have hsum := hI.add_posSemidef hK
  have he : γ • (1 : Matrix (b × b) (b × b) ℂ) +
      (virtualWeight rho - γ • (1 : Matrix (b × b) (b × b) ℂ)) = virtualWeight rho := by abel
  rwa [he] at hsum

theorem boundaryMatrix_weight (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    boundaryMatrix A n * virtualWeight rho =
      (fun w ij => (rho * wordProduct A w) ij.2 ij.1) := by
  ext w ⟨i,j⟩
  simp [Matrix.mul_apply,boundaryMatrix,virtualWeight,Matrix.kronecker_apply,
    Matrix.one_apply,Matrix.transpose_apply,Fintype.sum_prod_type,mul_ite,mul_assoc,mul_comm]

/-- Entrywise equality with the literal transfer-matrix density, including
the ordering of rho and the conjugate word. Not a support assumption. -/
theorem density_entry (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (w v : Word σ n) : density A n (virtualWeight rho) w v =
      (rho * wordProduct A w * (wordProduct A v)ᴴ).trace := by
  unfold density
  rw [boundaryMatrix_weight]
  change (∑ ij : b × b, (rho * wordProduct A w) ij.2 ij.1 * star (wordProduct A v ij.2 ij.1)) =
    ∑ j : b, ∑ i : b, (rho * wordProduct A w) j i * star (wordProduct A v j i)
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

#print axioms virtualWeight_posDef
#print axioms boundaryMatrix_weight
#print axioms density_entry
end B22Continuation.MPSCanonicalDensity
