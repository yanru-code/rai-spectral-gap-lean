
import MPSProjectedConsistency
import FiniteFaceBeta

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace BigOperators
set_option maxHeartbeats 300000
namespace B22Continuation.MPSBetaOptimization
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.MPSProjectedConsistency
open B22Continuation.QFaceIsometry B22Continuation.FaceDualReturn
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

/-- The manuscript's literal PSD-matrix domain, including its complex trace normalization. -/
def rawFeasible (A : σ → Matrix b b ℂ) (n : ℕ) (G : HermitianMatrix (Word σ (n+1))) :
    Set (Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) := { C | C.PosSemidef ∧
      C = excitedProjection A (n+1) * C * excitedProjection A (n+1) ∧
      (C * HermitianMatrix.toMatrix _ G).trace = 1 ∧
      excitedProjection A n * (traceLeft C - traceRight C) * excitedProjection A n = 0 }

theorem normalization_iff {n : ℕ} (G C : HermitianMatrix (Word σ (n+1))) :
    (HermitianMatrix.toMatrix _ C * HermitianMatrix.toMatrix _ G).trace = 1 ↔ inner ℝ G C = 1 := by
  rw [HermitianMatrix.trace_mul_eq_ofReal_inner,real_inner_comm G C]
  constructor
  · intro h
    simpa using congrArg Complex.re h
  · intro h
    simpa using congrArg (fun x : ℝ => (x : ℂ)) h

theorem feasibility_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G C : HermitianMatrix (Word σ (n+1))) :
    C ∈ faceFeasible (excitedProjection A (n+1)) G (coefficient A n) ↔
      HermitianMatrix.toMatrix _ C ∈ rawFeasible A n G := by
  constructor
  · rintro ⟨hpos,hface,hnorm,hcons⟩
    exact ⟨hpos,hface,(normalization_iff G C).mpr hnorm,
      (projectedMap_zero_iff A n C).mp ((finite_constraints_iff_projected A n C).mp hcons)⟩
  · rintro ⟨hpos,hface,hnorm,hcons⟩
    exact ⟨hpos,hface,(normalization_iff G C).mp hnorm,
      (finite_constraints_iff_projected A n C).mpr ((projectedMap_zero_iff A n C).mpr hcons)⟩

def rawObjectiveImage (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) : Set ℝ :=
  (fun C => (C * HermitianMatrix.toMatrix _ H).trace.re) '' rawFeasible A n G
def finiteObjectiveImage (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) : Set ℝ :=
  (fun C => inner ℝ H C) '' faceFeasible (excitedProjection A (n+1)) G (coefficient A n)

/-- Equality of all attainable objective values, not merely one inequality. -/
theorem objective_image_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) : rawObjectiveImage A n G H = finiteObjectiveImage A n G H := by
  ext z
  constructor
  · rintro ⟨M,hM,rfl⟩
    let C := HermitianMatrix.ofMatrix (Word σ (n+1)) M hM.1.isHermitian
    have hCM : HermitianMatrix.toMatrix _ C = M := HermitianMatrix.toMatrix_ofMatrix _ _ _
    have hC : C ∈ faceFeasible (excitedProjection A (n+1)) G (coefficient A n) := by
      apply (feasibility_equivalence A n G C).mpr
      rwa [hCM]
    refine ⟨C,hC,?_⟩
    change inner ℝ H C = (M * HermitianMatrix.toMatrix _ H).trace.re
    rw [HermitianMatrix.inner_eq_re_trace_mul,hCM,Matrix.trace_mul_comm]
  · rintro ⟨C,hC,rfl⟩
    refine ⟨HermitianMatrix.toMatrix _ C,(feasibility_equivalence A n G C).mp hC,?_⟩
    change (HermitianMatrix.toMatrix _ C * HermitianMatrix.toMatrix _ H).trace.re = inner ℝ H C
    rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]

theorem beta_value_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) :
    sInf (rawObjectiveImage A n G H) = sInf (finiteObjectiveImage A n G H) := by
  rw [objective_image_equivalence]

theorem minimum_value_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) (p : ℝ) :
    IsLeast (rawObjectiveImage A n G H) p ↔ IsLeast (finiteObjectiveImage A n G H) p := by
  rw [objective_image_equivalence]

theorem coefficient_sum_to_auxiliary (A : σ → Matrix b b ℂ) (n : ℕ) (a : BoundaryIndex A n → ℝ) :
    (∑ j, a j • coefficient A n j) =
      coboundaryH ((∑ j, a j • boundaryBasis A n j).val) := by
  rw [← boundaryAdjoint_formula A n]
  simp only [map_sum,map_smul,coefficient]

theorem auxiliary_to_coefficient_sum (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : faceSpace (excitedProjection A n)) : coboundaryH B.val =
    ∑ j, (boundaryBasis A n).repr B j • coefficient A n j := by
  have h := congrArg (boundaryAdjoint A n) ((boundaryBasis A n).sum_repr B)
  simp only [map_sum,map_smul,coefficient] at h
  rw [boundaryAdjoint_formula] at h
  exact h.symm

theorem dual_auxiliary_equivalence (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) (k : ℝ) :
    (∃ a : BoundaryIndex A n → ℝ,
      (HermitianMatrix.toMatrix _ (H-k • G+∑ j, a j • coefficient A n j)).PosSemidef) ↔
    (∃ B : faceSpace (excitedProjection A n),
      (HermitianMatrix.toMatrix _ (H-k • G+coboundaryH B.val)).PosSemidef) := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨∑ j, a j • boundaryBasis A n j,?_⟩
    rwa [← coefficient_sum_to_auxiliary]
  · rintro ⟨B,hB⟩
    refine ⟨fun j => (boundaryBasis A n).repr B j,?_⟩
    rwa [← auxiliary_to_coefficient_sum]

#print axioms feasibility_equivalence
#print axioms objective_image_equivalence
#print axioms beta_value_equivalence
#print axioms minimum_value_equivalence
#print axioms coefficient_sum_to_auxiliary
#print axioms auxiliary_to_coefficient_sum
#print axioms dual_auxiliary_equivalence
end B22Continuation.MPSBetaOptimization
