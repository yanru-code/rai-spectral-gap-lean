import MPSNormalizedBeta
import MPSRawBounds

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSCanonicalState
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Exact manuscript coordinate Gamma_r(w,(a,b))=(A_w)_(a,b). -/
def manuscriptGamma (A : σ → Matrix b b ℂ) (n : ℕ) : Matrix (Word σ n) (b × b) ℂ :=
  fun w ab => wordProduct A w ab.1 ab.2

def manuscriptMap (A : σ → Matrix b b ℂ) (n : ℕ) :
    Matrix b b ℂ →ₗ[ℂ] EuclideanSpace ℂ (Word σ n) :=
  (boundaryMap A n).comp (Matrix.transposeLinearEquiv b b ℂ ℂ).toLinearMap

theorem manuscriptMap_entry (A : σ → Matrix b b ℂ) (n : ℕ) (B : Matrix b b ℂ) (w : Word σ n) :
    manuscriptMap A n B w = ∑ ab : b × b, manuscriptGamma A n w ab * B ab.1 ab.2 := by
  change (Bᵀ * wordProduct A w).trace = _
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,manuscriptGamma]
  rw [Finset.sum_comm]
  congr 1
  funext i
  congr 1
  funext j
  exact mul_comm _ _

theorem manuscript_range_eq (A : σ → Matrix b b ℂ) (n : ℕ) :
    (manuscriptMap A n).range = groundSpace A n := by
  ext v
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨Bᵀ,rfl⟩
  · rintro ⟨B,rfl⟩
    refine ⟨Bᵀ,?_⟩
    change boundaryMap A n Bᵀᵀ=boundaryMap A n B
    rw [Matrix.transpose_transpose]

theorem manuscript_injective_iff (A : σ → Matrix b b ℂ) (n : ℕ) :
    Function.Injective (manuscriptMap A n) ↔ Function.Injective (boundaryMap A n) := by
  constructor
  · intro h B C hBC
    have ht : Bᵀ=Cᵀ := h (by
      change boundaryMap A n Bᵀᵀ=boundaryMap A n Cᵀᵀ
      simpa only [Matrix.transpose_transpose] using hBC)
    exact Matrix.transpose_injective ht
  · intro h B C hBC
    exact Matrix.transpose_injective (h hBC)

def manuscriptProjection (A : σ → Matrix b b ℂ) (n : ℕ) : Matrix (Word σ n) (Word σ n) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis
    (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis (manuscriptMap A n).range.starProjection.toLinearMap

theorem manuscriptProjection_eq (A : σ → Matrix b b ℂ) (n : ℕ) :
    manuscriptProjection A n=groundProjection A n := by
  simp only [manuscriptProjection,manuscript_range_eq,groundProjection]

/-- This physical-density weight is rho^T tensor I, NOT the manuscript's
whitening Gram-limit S=I tensor rho. They have distinct roles. -/
def manuscriptWeight (rho : Matrix b b ℂ) : Matrix (b × b) (b × b) ℂ :=
  rhoᵀ ⊗ₖ (1 : Matrix b b ℂ)

theorem manuscriptGamma_weight (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    manuscriptGamma A n * manuscriptWeight rho =
      (fun w ab => (rho * wordProduct A w) ab.1 ab.2) := by
  ext w ⟨a,b⟩
  simp [Matrix.mul_apply,manuscriptGamma,manuscriptWeight,Matrix.one_apply,
    Matrix.transpose_apply,Fintype.sum_prod_type,mul_ite,mul_assoc,mul_comm]

def manuscriptDensity (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    Matrix (Word σ n) (Word σ n) ℂ :=
  manuscriptGamma A n * manuscriptWeight rho * (manuscriptGamma A n)ᴴ

theorem manuscriptDensity_eq (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    manuscriptDensity A n rho=localDensity A n rho := by
  unfold manuscriptDensity
  rw [manuscriptGamma_weight]
  ext w v
  change (∑ ab : b × b, (rho * wordProduct A w) ab.1 ab.2 * star (wordProduct A v ab.1 ab.2)) =
    ∑ a : b, ∑ c : b, (rho * wordProduct A w) a c * star (wordProduct A v a c)
  rw [Fintype.sum_prod_type]

def manuscriptExpectation (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (O : Matrix (Word σ n) (Word σ n) ℂ) : ℂ := (O * manuscriptDensity A n rho).trace

theorem all_local_expectations (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (O : Matrix (Word σ n) (Word σ n) ℂ) :
    manuscriptExpectation A n rho O=(O * localDensity A n rho).trace := by
  rw [manuscriptExpectation,manuscriptDensity_eq]

theorem matrix_unit_order (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (w v : Word σ n) : manuscriptExpectation A n rho (Matrix.single v w 1) =
      (rho * wordProduct A w * (wordProduct A v)ᴴ).trace := by
  rw [all_local_expectations,Matrix.trace_mul_comm,Matrix.trace_mul_single]
  simp [localDensity]

#print axioms manuscriptMap_entry
#print axioms manuscript_range_eq
#print axioms manuscript_injective_iff
#print axioms manuscriptProjection_eq
#print axioms manuscriptGamma_weight
#print axioms manuscriptDensity_eq
#print axioms all_local_expectations
#print axioms matrix_unit_order
end B22Continuation.MPSManuscriptCoordinates
