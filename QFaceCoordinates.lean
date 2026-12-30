import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Matrix
namespace B22Continuation.QFaceCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An actual orthonormal coordinate matrix for an arbitrary Hermitian projection.
No coordinate-existence hypothesis is imposed. -/
theorem exists_orthonormal_coordinates (Q : Matrix ι ι ℂ)
    (hQ : Q.IsHermitian) (hQQ : Q * Q = Q) :
    ∃ (r : ℕ) (U : Matrix ι (Fin r) ℂ), Uᴴ * U = 1 ∧ U * Uᴴ = Q := by
  let E := EuclideanSpace ℂ ι
  let A : E →ₗ[ℂ] E := Q.toEuclideanLin
  let W := LinearMap.range A
  let r := Module.finrank ℂ W
  let b := stdOrthonormalBasis ℂ W
  let T : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] E :=
    W.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let en := EuclideanSpace.basisFun ι ℂ
  let er := EuclideanSpace.basisFun (Fin r) ℂ
  have hAm : LinearMap.toMatrix en.toBasis en.toBasis A = Q := by
    exact LinearMap.toMatrix_toLin en.toBasis en.toBasis Q
  have hTA : T.adjoint ∘ₗ T.toLinearMap = LinearMap.id := T.adjoint_comp_self'
  have hrange : LinearMap.range T.toLinearMap = W := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (b.repr.symm y).property
    · intro hx
      refine ⟨b.repr ⟨x, hx⟩, ?_⟩
      simp [T]
  have hAid : IsIdempotentElem A := by
    apply (LinearMap.toMatrix en.toBasis en.toBasis).injective
    change LinearMap.toMatrix en.toBasis en.toBasis (A * A) =
      LinearMap.toMatrix en.toBasis en.toBasis A
    rw [LinearMap.toMatrix_mul, hAm]
    exact hQQ
  have hAsym : A.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ
  have hBid : IsIdempotentElem (T.toLinearMap ∘ₗ T.adjoint) := by
    change (T.toLinearMap ∘ₗ T.adjoint) * (T.toLinearMap ∘ₗ T.adjoint) = _
    apply LinearMap.ext
    intro x
    have hi := LinearMap.congr_fun hTA (T.adjoint x)
    change T (T.adjoint (T (T.adjoint x))) = T (T.adjoint x)
    exact congrArg T hi
  have hBA : T.toLinearMap ∘ₗ T.adjoint = A := by
    apply LinearMap.IsStarProjection.ext
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mpr
        ⟨hBid, LinearMap.isSymmetric_self_comp_adjoint _⟩)
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mpr ⟨hAid, hAsym⟩)
    rw [LinearMap.range_self_comp_adjoint, hrange]
  let U := LinearMap.toMatrix er.toBasis en.toBasis T.toLinearMap
  refine ⟨r, U, ?_, ?_⟩
  · have hm := congrArg (LinearMap.toMatrix er.toBasis er.toBasis) hTA
    change Uᴴ * U = 1
    rw [LinearMap.toMatrix_comp er.toBasis en.toBasis er.toBasis,
      LinearMap.toMatrix_adjoint er en, LinearMap.toMatrix_id] at hm
    exact hm
  · have hm := congrArg (LinearMap.toMatrix en.toBasis en.toBasis) hBA
    rw [LinearMap.toMatrix_comp en.toBasis er.toBasis en.toBasis,
      LinearMap.toMatrix_adjoint er en, hAm] at hm
    exact hm

#print axioms exists_orthonormal_coordinates
end B22Continuation.QFaceCoordinates
