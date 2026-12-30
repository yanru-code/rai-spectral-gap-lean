
import MPSPhysicalBeta

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 400000
namespace B22Continuation.MPSBetaStrongDual
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSOpenAtLength B22Continuation.MPSWordSpan
open B22Continuation.MPSFaithfulDensity B22Continuation.MPSProjectedConsistency
open B22Continuation.MPSBetaOptimization B22Continuation.MPSProjectionSize
open B22Continuation.FiniteFaceCertificate B22Continuation.MPSPhysicalBeta
open B22Continuation.QFaceIsometry
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

/-- Both primal and full-boundary dual attainment in literal matrix coordinates.
No optimizer, Slater point, finite optimal value, or H/Q support is assumed. -/
theorem actual_beta_attained_strong_dual (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (hR : s ≤ n+1)
    (hsize : Fintype.card b * Fintype.card b < (Fintype.card σ)^(n+1))
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h * density A 2 W).trace = 0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    ∃ (p : ℝ) (B : faceSpace (excitedProjection A n))
      (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ),
      C ∈ rawFeasible A n G ∧
      (C * HermitianMatrix.toMatrix _ H).trace.re = p ∧
      IsGLB (rawObjectiveImage A n G H) p ∧
      (HermitianMatrix.toMatrix _ (H-p • G+coboundaryH B.val)).PosSemidef := by
  dsimp only
  let G := actualG A s n hR
  let H := actualH h hh n (hs.trans hR)
  have hG : HermitianMatrix.toMatrix _ G = openAt (excitedProjection A s) (n+1) hR :=
    HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hH : HermitianMatrix.toMatrix _ H = openAt h (n+1) (hs.trans hR) :=
    HermitianMatrix.toMatrix_ofMatrix _ _ _
  obtain ⟨γ,hγ,hgap⟩ := canonicalAt_lower_bound A s hs hspan (n+1) hR
  obtain ⟨p,a,hglb,hcert⟩ := finite_face_certificate (excitedProjection A (n+1))
    (excitedProjection_hermitian A (n+1)) (excitedProjection_idempotent A (n+1))
    (excitedProjection_nonzero A (n+1) hsize) G H (coefficient A n)
    (by rw [hG]; exact canonicalAt_on_face A s hs hspan (n+1) hR)
    (by rw [hH]; exact openAt_on_face A h hh W hW hff (n+1) (hs.trans hR))
    hγ (by rwa [hG]) (coefficient_ground_annihilation A n) (coefficient_trace_zero A n)
  obtain ⟨B,hB⟩ := (dual_auxiliary_equivalence A n G H p).mp ⟨a,hcert⟩
  have hglbraw : IsGLB (rawObjectiveImage A n G H) p := by
    rw [objective_image_equivalence]
    exact hglb
  obtain ⟨C,hC,hmin⟩ := actual_primal_attainment A s n hs hspan hR hsize H
  have hpC : p ≤ (C * HermitianMatrix.toMatrix _ H).trace.re := hglbraw.1 ⟨C,hC,rfl⟩
  have hCp : (C * HermitianMatrix.toMatrix _ H).trace.re ≤ p := by
    apply hglbraw.2
    rintro z ⟨D,hD,rfl⟩
    exact hmin D hD
  exact ⟨p,B,C,hC,le_antisymm hCp hpC,hglbraw,hB⟩

theorem actual_beta_value (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m = ⊤) (hR : s ≤ n+1)
    (hsize : Fintype.card b * Fintype.card b < (Fintype.card σ)^(n+1))
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h * density A 2 W).trace = 0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    ∃ (p : ℝ) (B : faceSpace (excitedProjection A n)),
      IsLeast (rawObjectiveImage A n G H) p ∧ sInf (rawObjectiveImage A n G H) = p ∧
      0 ≤ p ∧ (HermitianMatrix.toMatrix _ (H-p • G+coboundaryH B.val)).PosSemidef := by
  dsimp only
  let G := actualG A s n hR
  let H := actualH h hh n (hs.trans hR)
  obtain ⟨p,B,C,hC,hCp,hglb,hcert⟩ := actual_beta_attained_strong_dual A s n hs hspan hR hsize W hW h hh hff
  have hleast : IsLeast (rawObjectiveImage A n G H) p := ⟨⟨C,hC,hCp⟩,hglb.1⟩
  have hn : 0 ≤ (C * HermitianMatrix.toMatrix _ H).trace.re :=
    (Complex.nonneg_iff.mp (hC.1.trace_mul_nonneg (openAt_psd h hh (n+1) (hs.trans hR)))).1
  exact ⟨p,B,hleast,hleast.csInf_eq,hCp ▸ hn,hcert⟩

#print axioms actual_beta_attained_strong_dual
#print axioms actual_beta_value
end B22Continuation.MPSBetaStrongDual
