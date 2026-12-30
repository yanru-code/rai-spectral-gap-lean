
import MPSNormalizedBeta

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 300000
namespace B22Continuation.MPSRawBounds
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSBetaOptimization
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

theorem raw_weak_duality (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) (k : ℝ)
    (B : faceSpace (excitedProjection A n))
    (hcert : (HermitianMatrix.toMatrix _ (H-k • G+coboundaryH B.val)).PosSemidef)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n G) :
    k ≤ (C * HermitianMatrix.toMatrix _ H).trace.re := by
  let X := HermitianMatrix.ofMatrix _ C hC.1.isHermitian
  have hX : HermitianMatrix.toMatrix _ X=C := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hf : X ∈ faceFeasible (excitedProjection A (n+1)) G (coefficient A n) := by
    apply (feasibility_equivalence A n G X).mpr
    rwa [hX]
  have hd : inner ℝ (coboundaryH B.val) X=0 := by
    rw [auxiliary_to_coefficient_sum A n B,sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left (coefficient A n j) X ((boundaryBasis A n).repr B j),hf.2.2.2 j,mul_zero]
  have hp : 0 ≤ inner ℝ (H-k • G+coboundaryH B.val) X := by
    rw [HermitianMatrix.inner_eq_re_trace_mul,hX]
    exact (Complex.nonneg_iff.mp (hcert.trace_mul_nonneg hC.1)).1
  rw [inner_add_left,inner_sub_left,real_inner_smul_left G X k,hf.2.2.1,hd,mul_one,add_zero] at hp
  have hobj : inner ℝ H X=(C * HermitianMatrix.toMatrix _ H).trace.re := by
    rw [HermitianMatrix.inner_eq_re_trace_mul,hX,Matrix.trace_mul_comm]
  rw [hobj] at hp
  linarith

theorem raw_trace_bound (A : σ → Matrix b b ℂ) (n : ℕ)
    (G : HermitianMatrix (Word σ (n+1))) (γ : ℝ)
    (hgap : (HermitianMatrix.toMatrix _ G-γ • excitedProjection A (n+1)).PosSemidef)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n G) :
    γ*C.trace.re ≤ 1 := by
  let Q := excitedProjection A (n+1)
  have hCQ : C*Q=C := by
    calc
      _ = (Q*C*Q)*Q := congrArg (fun X => X*Q) hC.2.1
      _ = Q*C*(Q*Q) := by simp only [Matrix.mul_assoc]
      _ = C := by rw [excitedProjection_idempotent A (n+1),← hC.2.1]
  have hp := (Complex.nonneg_iff.mp (hC.1.trace_mul_nonneg hgap)).1
  have hCQ' : C*excitedProjection A (n+1)=C := hCQ
  have he : 0 ≤ 1-γ*C.trace.re := by
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      hC.2.2.1,hCQ',Complex.sub_re,Complex.one_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hp
  linarith

theorem dual_bound_at_attained_beta (A : σ → Matrix b b ℂ) (n : ℕ)
    (G H : HermitianMatrix (Word σ (n+1))) (p : ℝ)
    (hleast : IsLeast (rawObjectiveImage A n G H) p) :
    ∀ (k : ℝ) (B : faceSpace (excitedProjection A n)),
      (HermitianMatrix.toMatrix _ (H-k • G+coboundaryH B.val)).PosSemidef → k ≤ p := by
  obtain ⟨C,hC,hCp⟩ := hleast.1
  intro k B hcert
  rw [← hCp]
  exact raw_weak_duality A n G H k B hcert C hC

#print axioms raw_weak_duality
#print axioms raw_trace_bound
#print axioms dual_bound_at_attained_beta
end B22Continuation.MPSRawBounds
