import NormalizedIdentity

noncomputable section
open SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 100000
namespace B22Continuation.NormalizedSlater

variable {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

local instance ambientRealHilbert : InnerProductSpace ℝ (EuclideanSpace ℂ (κ × κ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : κ × κ => ℂ)
local instance hermitianRealHilbert : InnerProductSpace ℝ (HermitianMatrix κ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (κ × κ)) (hermitianSubmodule κ)

/-- A specialized Slater application: both strict feasibility and finite value are derived.
The trace/support hypotheses still need the physical projected-boundary adapter. -/
theorem normalized_slater (g c : HermitianMatrix κ) (f : η → HermitianMatrix κ)
    (hg : (HermitianMatrix.toMatrix κ g).PosDef)
    (ht : 0 < inner ℝ g (identityPoint (κ := κ)))
    (hf : ∀ j, inner ℝ (f j) (identityPoint (κ := κ)) = 0) :
    CertifiedStrongDuality (V := HermitianMatrix κ) (W := EuclideanSpace ℝ (Option η))
      (HermitianMatrix.psdCone κ) (observations (coefficients g f)) c rhs := by
  have hstrict := normalized_identity_strict g f ht hf
  have hgint : g ∈ interior (ProperCone.innerDual
      (HermitianMatrix.psdCone κ : Set (HermitianMatrix κ)) : Set (HermitianMatrix κ)) := by
    rw [HermitianMatrix.innerDual_psdCone]
    exact (HermitianMatrix.mem_interior_psdCone_iff_posDef κ g).mpr hg
  apply normalized_conic_slater (V := HermitianMatrix κ) (W := EuclideanSpace ℝ (Option η))
    (HermitianMatrix.psdCone κ) (observations (coefficients g f)) c g rhs hstrict hgint
  intro x hx
  exact ((constraint_equivalence g f x).mp hx).1

#print axioms normalized_slater
end B22Continuation.NormalizedSlater
