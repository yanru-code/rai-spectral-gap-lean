import MPSManuscriptBeta
import MPSCanonicalKernel

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 350000
namespace B22Continuation.MPSDefectTransport
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSWordSpan B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSBetaOptimization
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSOpenAtLength
open B22Continuation.QFaceIsometry B22Continuation.PSDTraceSupport
open B22Continuation.QFaceBoundaryBounds
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)
local instance boundaryRealHilbert (A : σ → Matrix b b ℂ) (n : ℕ) :
    InnerProductSpace ℝ (faceSpace (excitedProjection A n)) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix (Word σ n)) (faceSpace (excitedProjection A n))

theorem canonical_window_face (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ) (i : Fin (k+1)) :
    window (excitedProjection A s) k i = excitedProjection A (s+k) *
      window (excitedProjection A s) k i * excitedProjection A (s+k) := by
  have hq := hermitian_idempotent_psd (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)
  have hann : ∀ v ∈ groundSpace A (s+k), window (excitedProjection A s) k i *ᵥ v.ofLp=0 := by
    intro v hv
    have hz := (canonicalParent_kernel A s hs hspan k v).mpr hv
    exact (psd_sum_kernel_iff (window (excitedProjection A s) k) (window_psd hq k) v.ofLp).mp hz i
  have hp := annihilation_projection_product A (s+k) _ hann
  apply supported_constraint_on_face (window_psd hq k i).isHermitian (excitedProjection_hermitian A (s+k))
  simpa only [excitedProjection,sub_sub_cancel] using hp

theorem boundary_trace_zero (A : σ → Matrix b b ℂ) (n : ℕ)
    (G : HermitianMatrix (Word σ (n+1)))
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n G)
    (B : faceSpace (excitedProjection A n)) :
    (C*coboundary (HermitianMatrix.toMatrix _ B.val)).trace=0 := by
  let X := HermitianMatrix.ofMatrix _ C hC.1.isHermitian
  have hX : HermitianMatrix.toMatrix _ X=C := HermitianMatrix.toMatrix_ofMatrix _ _ _
  have hf := (feasibility_equivalence A n G X).mpr (by rwa [hX])
  have hd : inner ℝ (coboundaryH B.val) X=0 := by
    rw [auxiliary_to_coefficient_sum A n B,sum_inner]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_left (coefficient A n j) X ((boundaryBasis A n).repr B j),hf.2.2.2 j,mul_zero]
  have hcob : HermitianMatrix.toMatrix _ (coboundaryH B.val)=coboundary (HermitianMatrix.toMatrix _ B.val) := by
    simp only [coboundaryH,HermitianMatrix.toMatrix_ofMatrix]
  rw [Matrix.trace_mul_comm,← hcob,← hX,HermitianMatrix.trace_mul_eq_ofReal_inner,hd]
  rfl

theorem adjacent_defect_equal (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ)
    (G : HermitianMatrix (Word σ (s+k+1)))
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ) (hC : C ∈ rawFeasible A (s+k) G)
    (i : Fin (k+1)) :
    (C*window (excitedProjection A s) (k+1) i.succ).trace=
      (C*window (excitedProjection A s) (k+1) i.castSucc).trace := by
  have hq := hermitian_idempotent_psd (excitedProjection_hermitian A s) (excitedProjection_idempotent A s)
  let X := HermitianMatrix.ofMatrix _ (window (excitedProjection A s) k i) (window_psd hq k i).isHermitian
  have hX : HermitianMatrix.toMatrix _ X=window (excitedProjection A s) k i := HermitianMatrix.toMatrix_ofMatrix _ _ _
  let B : faceSpace (excitedProjection A (s+k)) := ⟨X,by
    change HermitianMatrix.toMatrix _ X=excitedProjection A (s+k)*HermitianMatrix.toMatrix _ X*excitedProjection A (s+k)
    rw [hX]
    exact canonical_window_face A s hs hspan k i⟩
  have hz := boundary_trace_zero A (s+k) G C hC B
  change (C*coboundary (HermitianMatrix.toMatrix _ X)).trace=0 at hz
  rw [hX,coboundary,Matrix.mul_sub,Matrix.trace_sub,sub_eq_zero] at hz
  simpa only [window_succ,← embedRight_window] using hz

theorem every_defect_equal (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ)
    (G : HermitianMatrix (Word σ (s+k+1)))
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ) (hC : C ∈ rawFeasible A (s+k) G) :
    ∀ i : Fin (k+2), (C*window (excitedProjection A s) (k+1) i).trace=
      (C*window (excitedProjection A s) (k+1) 0).trace := by
  intro i
  induction i using Fin.induction with
  | zero => rfl
  | succ j hj => exact (adjacent_defect_equal A s hs hspan k G C hC j).trans hj

/-- Exact equal-defect normalization for every feasible C, hence in particular
for beta=0 obstructions. It does NOT assert beta>0 or a normalized-state density. -/
theorem canonical_defect_normalization (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ)
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+k) (actualG A s (s+k) (by omega))) (i : Fin (k+2)) :
    ((k+2 : ℕ) : ℂ) * (C*window (excitedProjection A s) (k+1) i).trace=1 := by
  have heq := every_defect_equal A s hs hspan k (actualG A s (s+k) (by omega)) C hC
  have hG : HermitianMatrix.toMatrix _ (actualG A s (s+k) (by omega))=
      openHamiltonian (excitedProjection A s) (k+1) := by
    rw [actualG,HermitianMatrix.toMatrix_ofMatrix]
    exact openAt_add _ (k+1) _
  have hn := hC.2.2.1
  rw [hG,openHamiltonian,Matrix.mul_sum,Matrix.trace_sum] at hn
  simp only [heq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hn
  rw [heq i]
  exact hn

#print axioms canonical_window_face
#print axioms boundary_trace_zero
#print axioms adjacent_defect_equal
#print axioms every_defect_equal
#print axioms canonical_defect_normalization
end B22Continuation.MPSDefectTransport
