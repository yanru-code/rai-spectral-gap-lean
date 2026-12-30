import B22CompactConvexFixedPoint
import MPSStationaryExists

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace B22Continuation.MPSPositiveEigenvector
open SemidefiniteProgram B22Continuation.QFaceIsometry
open B22Continuation.MPSStationaryExists B22Continuation.NormalizedSlater
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]

/-- Normalized nonlinear positive-map fixed point, using the imported
compact-convex Brouwer theorem. Nonvanishing must be established by the caller. -/
theorem positive_density_eigenvector
    (T : HermitianMatrix b →ₗ[ℝ] HermitianMatrix b)
    (hpos : ∀ X, X ∈ HermitianMatrix.psdCone b → T X ∈ HermitianMatrix.psdCone b)
    (htrace : ∀ X ∈ densitySet (b := b), 0<traceH (T X)) :
    ∃ X ∈ densitySet (b := b), ∃ r : ℝ, 0<r ∧ T X=r • X := by
  let f : HermitianMatrix b → HermitianMatrix b := fun X => (traceH (T X))⁻¹ • T X
  have hcT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hct : Continuous (fun X => traceH (T X)) :=
    (LinearMap.continuous_of_finiteDimensional (traceH (b:=b))).comp hcT
  have hc : ContinuousOn f densitySet := by
    intro X hX
    exact ((hct.continuousAt.inv₀ (ne_of_gt (htrace X hX))).smul hcT.continuousAt).continuousWithinAt
  have hm : Set.MapsTo f densitySet densitySet := by
    intro X hX
    refine ⟨(HermitianMatrix.psdCone b).smul_mem (hpos X hX.1) (inv_nonneg.mpr (htrace X hX).le),?_⟩
    change traceH ((traceH (T X))⁻¹ • T X)=1
    simp only [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt (htrace X hX))
  obtain ⟨X,hX,hfix⟩ := brouwer_fixedPoint_compactConvex_of_finiteDimensional
    (densitySet_nonempty (b:=b)) (densitySet_compact (b:=b)) (densitySet_convex (b:=b)) hc hm
  refine ⟨X,hX,traceH (T X),htrace X hX,?_⟩
  have he := congrArg (fun Y => traceH (T X) • Y) hfix
  simpa only [f,smul_smul,mul_inv_cancel₀ (ne_of_gt (htrace X hX)),one_smul] using he

set_option pp.fullNames true in
#print axioms positive_density_eigenvector
end B22Continuation.MPSPositiveEigenvector
