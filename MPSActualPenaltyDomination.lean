import MPSPositiveProjectionBounds

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 65000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualPenaltyDomination
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSCanonicalState B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSRawBufferPenalty
open B22Continuation.MPSOpenAtLength B22Continuation.MPSCutMomentBounds
open B22Continuation.MPSProjectionHilbertSchmidt B22Continuation.MPSPositiveProjectionBounds
open B22Continuation.MPSGeneralBufferEffectiveMoments B22Continuation.PSDTraceSupport
open B22Continuation.MPSRetainedPenaltyScalar B22Continuation.MPSPurificationNorms
variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]

theorem endpoint_window_last {q : ℕ} (X : Matrix (Word σ q) (Word σ q) ℂ) :
    ∀ k,window X k (Fin.last k)=leftPad X k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change embedLeft (window X k (Fin.last k))=embedLeft (leftPad X k)
    rw [ih]

theorem actual_penalty_eq (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (s a p : ℕ) (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1) :
    rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep=
      leftBufferQ A s a p+rightBufferQ A s a p+
        BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep := by
  have hk : s+(a+p)+1-(s+a)=p+1 := by omega
  have hL : blockWindow (excitedProjection A (s+a)) (s+(a+p)+1) (by omega) 0=leftBufferQ A s a p := by
    have he := block_cast_window (excitedProjection A (s+a))
      (show (s+a)+(p+1)=s+(a+p)+1 by omega) (0 : Fin (p+2))
    simp only [Fin.val_zero] at he
    rw [show (⟨0,by omega⟩ : Fin (s+(a+p)+1-(s+a)+1))=0 from Fin.ext (by simp)] at he
    simpa only [window_zero,leftBufferQ,Fin.val_zero] using he.symm
  have hR : blockWindow (excitedProjection A (s+a)) (s+(a+p)+1) (by omega)
      ⟨s+(a+p)+1-(s+a),by omega⟩=rightBufferQ A s a p := by
    have he := block_cast_window (excitedProjection A (s+a))
      (show (s+a)+(p+1)=s+(a+p)+1 by omega) (Fin.last (p+1))
    have hi : (⟨(Fin.last (p+1)).val,by omega⟩ : Fin (s+(a+p)+1-(s+a)+1))=
        ⟨s+(a+p)+1-(s+a),by omega⟩ := by apply Fin.ext;simp only [Fin.val_mk,Fin.val_last];omega
    rw [hi] at he
    simpa only [endpoint_window_last,rightBufferQ] using he.symm
  simp only [rawBufferPenalty,hL,hR]

theorem actual_penalty_domination (A : σ → Matrix b b ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (s a p : ℕ) (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1) :
    let W := rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep
    let F := bufferFilter A s a p
    let B := BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep
    (W-(1-F)).PosSemidef ∧ (W-B).PosSemidef := by
  have hq := bufferQ_psd A s a p
  have hc : Commute (leftBufferQ A s a p) (rightBufferQ A s a p) := actual_buffer_commute A s a p (by omega)
  have hprod := Matrix.nonneg_iff_posSemidef.mp (hc.mul_nonneg hq.1.nonneg hq.2.nonneg)
  have hB := (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (leftCutIndex (s+a) _ hell hsep)).add
    (physicalWindow_psd h hh (s+(a+p)+1) (by omega) (rightCutIndex (s+a) _ hell hsep))
  change (BL h (s+a) (s+(a+p)+1) hell hsep+BR h (s+a) (s+(a+p)+1) hell hsep).PosSemidef at hB
  constructor
  · convert hprod.add hB using 1
    rw [actual_penalty_eq,bufferFilter]
    noncomm_ring
  · convert hq.1.add hq.2 using 1
    rw [actual_penalty_eq]
    abel


#print axioms endpoint_window_last
#print axioms actual_penalty_eq
#print axioms actual_penalty_domination
end B22Continuation.MPSActualPenaltyDomination
