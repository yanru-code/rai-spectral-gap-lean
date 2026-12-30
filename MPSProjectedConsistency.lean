
import MPSMarginals
import QFaceIsometry

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 350000
namespace B22Continuation.MPSProjectedConsistency
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.QFaceIsometry
open B22Continuation.PSDTraceSupport B22Continuation.QFaceBoundaryBounds
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

local instance projectedAmbientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance projectedHermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

local instance projectedFaceRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

def projectedMapH (A : σ → Matrix b b ℂ) (n : ℕ) :
    HermitianMatrix (Word σ (n+1)) →ₗ[ℝ] HermitianMatrix (Word σ n) :=
  (compressH (excitedProjection A n)).comp (marginalDifference n)

theorem projectedMapH_on_face (A : σ → Matrix b b ℂ) (n : ℕ)
    (C : HermitianMatrix (Word σ (n+1))) : projectedMapH A n C ∈ faceSpace (excitedProjection A n) := by
  change HermitianMatrix.toMatrix (Word σ n) (projectedMapH A n C) =
    excitedProjection A n * HermitianMatrix.toMatrix (Word σ n) (projectedMapH A n C) * excitedProjection A n
  simp only [projectedMapH,LinearMap.comp_apply,toMatrix_compressH]
  exact compression_face (excitedProjection A n) (excitedProjection_hermitian A n)
    (excitedProjection_idempotent A n) _

def projectedMap (A : σ → Matrix b b ℂ) (n : ℕ) :
    HermitianMatrix (Word σ (n+1)) →ₗ[ℝ] faceSpace (excitedProjection A n) where
  toFun C := ⟨projectedMapH A n C,projectedMapH_on_face A n C⟩
  map_add' C D := Subtype.ext (map_add (projectedMapH A n) C D)
  map_smul' a C := Subtype.ext (map_smul (projectedMapH A n) a C)

theorem matrix_projectedMap (A : σ → Matrix b b ℂ) (n : ℕ)
    (C : HermitianMatrix (Word σ (n+1))) :
    HermitianMatrix.toMatrix (Word σ n) (projectedMap A n C).val =
      excitedProjection A n * (traceLeft (HermitianMatrix.toMatrix _ C) -
      traceRight (HermitianMatrix.toMatrix _ C)) * excitedProjection A n := by
  change HermitianMatrix.toMatrix _ (compressH (excitedProjection A n) (marginalDifference n C)) = _
  rw [toMatrix_compressH,B22Continuation.QFaceAlgebra.compress,
    (excitedProjection_hermitian A n).eq,toMatrix_marginalDifference]

theorem projectedMap_zero_iff (A : σ → Matrix b b ℂ) (n : ℕ)
    (C : HermitianMatrix (Word σ (n+1))) : projectedMap A n C = 0 ↔
    excitedProjection A n * (traceLeft (HermitianMatrix.toMatrix _ C) -
      traceRight (HermitianMatrix.toMatrix _ C)) * excitedProjection A n = 0 := by
  constructor
  · intro h
    rw [← matrix_projectedMap A n C,h]
    exact HermitianMatrix.toMatrix_zero _
  · intro h
    apply Subtype.ext
    apply hermitian_ext
    change HermitianMatrix.toMatrix _ (projectedMap A n C).val = HermitianMatrix.toMatrix _ 0
    rw [matrix_projectedMap,h,HermitianMatrix.toMatrix_zero]

def boundaryAdjoint (A : σ → Matrix b b ℂ) (n : ℕ) :
    faceSpace (excitedProjection A n) →ₗ[ℝ] HermitianMatrix (Word σ (n+1)) :=
  LinearMap.adjoint (𝕜 := ℝ) (E := HermitianMatrix (Word σ (n+1)))
    (F := faceSpace (excitedProjection A n)) (projectedMap A n)

theorem boundaryAdjoint_formula (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : faceSpace (excitedProjection A n)) : boundaryAdjoint A n B = coboundaryH B.val := by
  apply ext_inner_right ℝ
  intro C
  rw [boundaryAdjoint,LinearMap.adjoint_inner_left]
  change inner ℝ B.val (compressH (excitedProjection A n) (marginalDifference n C)) = _
  have hfix : liftH (excitedProjection A n) B.val = B.val := by
    apply hermitian_ext
    rw [toMatrix_liftH]
    change excitedProjection A n * HermitianMatrix.toMatrix _ B.val * (excitedProjection A n)ᴴ = _
    rw [(excitedProjection_hermitian A n).eq]
    exact B.property.symm
  have hp := observable_coordinates (excitedProjection A n) B.val (marginalDifference n C)
  rw [hfix] at hp
  rw [← hp,marginal_pairing]

def boundaryBasis (A : σ → Matrix b b ℂ) (n : ℕ) := stdOrthonormalBasis ℝ (faceSpace (excitedProjection A n))
abbrev BoundaryIndex (A : σ → Matrix b b ℂ) (n : ℕ) := Fin (Module.finrank ℝ (faceSpace (excitedProjection A n)))
def coefficient (A : σ → Matrix b b ℂ) (n : ℕ) (j : BoundaryIndex A n) : HermitianMatrix (Word σ (n+1)) :=
  boundaryAdjoint A n (boundaryBasis A n j)

theorem coefficient_trace_zero (A : σ → Matrix b b ℂ) (n : ℕ) (j : BoundaryIndex A n) :
    (HermitianMatrix.toMatrix _ (coefficient A n j)).trace = 0 := by
  rw [coefficient,boundaryAdjoint_formula]
  simp only [coboundaryH,HermitianMatrix.toMatrix_ofMatrix,coboundary_trace_zero]

theorem coefficient_ground_annihilation (A : σ → Matrix b b ℂ) (n : ℕ) (j : BoundaryIndex A n) :
    HermitianMatrix.toMatrix _ (coefficient A n j) * (1-excitedProjection A (n+1)) = 0 := by
  rw [coefficient,boundaryAdjoint_formula]
  simp only [coboundaryH,HermitianMatrix.toMatrix_ofMatrix]
  exact coboundary_ground_annihilation A n _ (boundaryBasis A n j).property

theorem finite_constraints_iff_projected (A : σ → Matrix b b ℂ) (n : ℕ)
    (C : HermitianMatrix (Word σ (n+1))) :
    (∀ j, inner ℝ (coefficient A n j) C = 0) ↔ projectedMap A n C = 0 := by
  constructor
  · intro h
    apply (boundaryBasis A n).repr.injective
    apply PiLp.ext
    intro j
    rw [show (boundaryBasis A n).repr (0 : faceSpace (excitedProjection A n)) = 0 from
      (boundaryBasis A n).repr.toLinearEquiv.map_zero]
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (boundaryBasis A n j) (projectedMap A n C) = 0
    have hj := h j
    rw [coefficient,boundaryAdjoint,LinearMap.adjoint_inner_left] at hj
    exact hj
  · intro h j
    rw [coefficient,boundaryAdjoint,LinearMap.adjoint_inner_left,h]
    change inner ℝ (boundaryBasis A n j).val (0 : HermitianMatrix (Word σ n)) = 0
    exact inner_zero_right (𝕜 := ℝ) _

#print axioms projectedMap_zero_iff
#print axioms boundaryAdjoint_formula
#print axioms coefficient_trace_zero
#print axioms coefficient_ground_annihilation
#print axioms finite_constraints_iff_projected
end B22Continuation.MPSProjectedConsistency
