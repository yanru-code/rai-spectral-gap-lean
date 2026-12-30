import MPSPhysicalConcatenation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 300000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawBufferReparametrization
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPhysicalFilteredPullback B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSGroundProjection
open B22Continuation.MPSPaddingTransport B22Continuation.MPSDisjointPadding
open B22Continuation.MPSRightBufferBound B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSLocalParent
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem filter_original_cast (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    bufferFilter A s a p=castMat (Nat.add_assoc s a (p+1))
      (rightPad (groundProjection A (s+a)) (p+1)*leftPad (groundProjection A (s+a)) (p+1)) := by
  have hL : 1-rightPad (excitedProjection A (s+a)) (p+1)=rightPad (groundProjection A (s+a)) (p+1) := by
    rw [excitedProjection,rightPad_sub,rightPad_one,sub_sub_cancel]
  have hR : 1-leftPad (excitedProjection A (s+a)) (p+1)=leftPad (groundProjection A (s+a)) (p+1) := by
    rw [excitedProjection,leftPad_sub,leftPad_one,sub_sub_cancel]
  have hLc := congrArg (castMat (Nat.add_assoc s a (p+1))) hL
  have hRc := congrArg (castMat (Nat.add_assoc s a (p+1))) hR
  simp only [castMat_sub,castMat_one] at hLc hRc
  unfold bufferFilter leftBufferQ rightBufferQ
  rw [hLc,hRc,castMat_mul]

theorem endFilter_cast_count (A : σ → Matrix b b ℂ) (ell k d : ℕ) (h : k+ell=d) :
    castMat (congrArg (fun n => ell+n) h) (endFilter A ell k)=
      rightPad (groundProjection A ell) d*leftPad (groundProjection A ell) d := by
  subst d
  rfl

theorem actual_filter_reparametrization (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1) :
    let ell := s+a
    let k := p+1-ell
    let hN : ell+(k+ell)=s+(a+p)+1 := by omega
    castMat hN (endFilter A ell k)=bufferFilter A s a p := by
  dsimp only
  have hk : p+1-(s+a)+(s+a)=p+1 := by omega
  have hc := congrArg (fun n => (s+a)+n) hk
  change castMat (hc.trans (Nat.add_assoc s a (p+1))) (endFilter A (s+a) (p+1-(s+a)))=_
  rw [← castMat_trans hc (Nat.add_assoc s a (p+1)),endFilter_cast_count A (s+a) (p+1-(s+a)) (p+1) hk]
  exact (filter_original_cast A s a p).symm

#print axioms filter_original_cast
#print axioms endFilter_cast_count
#print axioms actual_filter_reparametrization
end B22Continuation.MPSRawBufferReparametrization
