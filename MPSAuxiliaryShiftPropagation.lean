import MPSPhysicalBufferAnnihilation

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace B22Continuation.MPSAuxiliaryShiftPropagation
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSCanonicalKernel
open B22Continuation.MPSLocalParent B22Continuation.MPSRightBufferBound
open B22Continuation.MPSLocalParent B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSPaddingTransport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem left_preserves_ground_zero (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A n,B*ᵥv.ofLp=0) :
    ∀ v ∈ groundSpace A (n+1),embedLeft B*ᵥv.ofLp=0 := by
  intro v hv
  apply (embedLeft_kernel_iff _ _).mpr
  intro a
  exact hz _ (left_nesting A n hv a)

theorem right_preserves_ground_zero (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A n,B*ᵥv.ofLp=0) :
    ∀ v ∈ groundSpace A (n+1),embedRight B*ᵥv.ofLp=0 := by
  intro v hv
  apply (embedRight_kernel_iff _ _).mpr
  intro a
  exact hz _ (right_nesting A n hv a)

theorem rightPad_preserves_shift (A : σ → Matrix b b ℂ) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A (n+1),(embedLeft Y-embedRight Y)*ᵥv.ofLp=0) :
    ∀ k,∀ v ∈ groundSpace A (n+k+1),
      (embedLeft (rightPad Y k)-embedRight (rightPad Y k))*ᵥv.ofLp=0 := by
  intro k
  induction k with
  | zero => exact hz
  | succ k ih =>
    have he : embedLeft (rightPad Y (k+1))-embedRight (rightPad Y (k+1))=
        embedRight (embedLeft (rightPad Y k)-embedRight (rightPad Y k)) := by
      change embedLeft (embedRight (rightPad Y k))-embedRight (embedRight (rightPad Y k))=_
      rw [embed_commute,embedRight_sub]
    rw [he]
    exact right_preserves_ground_zero A (n+k+1) _ ih

/-- Exact support equality between ANY two end positions. No mixing,
infinite state or ground-state uniqueness premise is used. -/
theorem end_shift_on_ground (A : σ → Matrix b b ℂ) (n : ℕ)
    (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hz : ∀ v ∈ groundSpace A (n+1),(embedLeft Y-embedRight Y)*ᵥv.ofLp=0) :
    ∀ k,∀ v ∈ groundSpace A (n+k),(leftPad Y k-rightPad Y k)*ᵥv.ofLp=0 := by
  intro k
  induction k with
  | zero => intro v hv;simp only [leftPad,rightPad,sub_self,Matrix.zero_mulVec]
  | succ k ih =>
    intro v hv
    have h1 := left_preserves_ground_zero A (n+k) _ ih v hv
    have h2 := rightPad_preserves_shift A n Y hz k v hv
    have he : leftPad Y (k+1)-rightPad Y (k+1)=
        embedLeft (leftPad Y k-rightPad Y k)+
          (embedLeft (rightPad Y k)-embedRight (rightPad Y k)) := by
      change embedLeft (leftPad Y k)-embedRight (rightPad Y k)=_
      rw [embedLeft_sub]
      abel
    rw [he,Matrix.add_mulVec,h1,h2,add_zero]

#print axioms left_preserves_ground_zero
#print axioms right_preserves_ground_zero
#print axioms rightPad_preserves_shift
#print axioms end_shift_on_ground
end B22Continuation.MPSAuxiliaryShiftPropagation
