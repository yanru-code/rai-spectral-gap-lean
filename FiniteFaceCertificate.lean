import FaceDualReturn

noncomputable section
open Matrix SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 250000
namespace B22Continuation.FiniteFaceCertificate
open B22Continuation.QFaceIsometry B22Continuation.NormalizedSlater
open B22Continuation.FaceSlater B22Continuation.FaceDualReturn
open B22Continuation.QFaceBoundaryBounds
variable {ι η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

/-- Complete finite Q-face dual certificate in the original Hermitian space.
No Slater, finite-value, coordinate-existence or optimizer assumption occurs.
This is NOT the infinite-volume MPS theorem or the full beta dichotomy. -/
theorem finite_face_certificate (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hne : Q ≠ 0)
    (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (hG : HermitianMatrix.toMatrix ι G = Q * HermitianMatrix.toMatrix ι G * Q)
    (hH : HermitianMatrix.toMatrix ι H = Q * HermitianMatrix.toMatrix ι H * Q)
    {γ : ℝ} (hγ : 0 < γ) (hgap : (HermitianMatrix.toMatrix ι G - γ • Q).PosSemidef)
    (hFP : ∀ j, HermitianMatrix.toMatrix ι (F j) * (1-Q) = 0)
    (htr : ∀ j, (HermitianMatrix.toMatrix ι (F j)).trace = 0) :
    ∃ (p : ℝ) (a : η → ℝ),
      IsGLB ((fun C => inner ℝ H C) '' faceFeasible Q G F) p ∧
      (HermitianMatrix.toMatrix ι (H - p • G + ∑ j, a j • F j)).PosSemidef := by
  obtain ⟨r,U,hU,hUQ,hs⟩ := relative_face_slater (ι := ι) (η := η)
    Q hQ hQQ hne G H F hγ hgap hFP htr
  obtain ⟨p,y,hval,hyopt,hyobj,_⟩ := hs
  letI : Nonempty (Fin r) := coordinates_nonempty U Q hUQ hne
  have hcg : (HermitianMatrix.toMatrix (Fin r) (compressH U G)).PosDef := by
    rw [toMatrix_compressH]
    exact compressed_normalizer_posDef U Q _ hU hUQ hγ hgap
  have hstrict := normalized_identity_strict (κ := Fin r) (η := η) (compressH U G)
    (fun j => compressH U (F j)) (identity_normalizer_positive _ hcg)
    (fun j => compressed_constraint_identity_zero U Q hUQ (F j) (hFP j) (htr j))
  have hglb := (ConicProgram.primalValue_eq_coe_iff_isGLB
    (V := HermitianMatrix (Fin r)) (V' := EuclideanSpace ℝ (Option η)) hstrict.feasible).mp hval
  have hglbOrig : IsGLB ((fun C => inner ℝ H C) '' faceFeasible Q G F) p := by
    rw [objective_image_equality U Q hU hUQ G H F]
    exact hglb
  have hF : ∀ j, HermitianMatrix.toMatrix ι (F j) = Q * HermitianMatrix.toMatrix ι (F j) * Q :=
    fun j => supported_constraint_on_face (HermitianMatrix.toMatrix_isHermitian ι (F j)) hQ (hFP j)
  have hp := dual_slack_original_coordinates U Q hUQ G H F hG hH hF y hyopt.1
  have hyval : y none = p := by simpa only [dual_objective_coordinate] using hyobj
  rw [hyval] at hp
  refine ⟨p,(fun j => -y (some j)),hglbOrig,?_⟩
  have heq : H - p • G + ∑ j, (-y (some j)) • F j = H - p • G - ∑ j, y (some j) • F j := by
    simp [neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rwa [heq]

#print axioms finite_face_certificate
end B22Continuation.FiniteFaceCertificate
