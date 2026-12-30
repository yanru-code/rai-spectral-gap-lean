import MPSRawBufferFaceTransport

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSNestedPenaltyTrace
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSRawPairPlacement
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSRawMomentTransport B22Continuation.MPSRawBufferPenalty
open B22Continuation.MPSGroundProjection B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSLocalStarAlgebraEmbedding
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem block_add {u N : ℕ} (B C : Matrix (Word σ u) (Word σ u) ℂ)
    (hu : u≤N) (i : Fin (N-u+1)) :
    blockWindow (B+C) N hu i=blockWindow B N hu i+blockWindow C N hu i := by
  simp only [blockWindow,← placementHom_apply,← castHom_apply,map_add]

theorem nested_block_zero {u R N : ℕ} (B : Matrix (Word σ u) (Word σ u) ℂ)
    (hu : u≤R) (hR : R≤N) (i : Fin (R-u+1)) :
    blockWindow (blockWindow B R hu i) N hR 0=
      blockWindow B N (by omega) ⟨i.val,by have:=i.isLt;omega⟩ := by
  change blockWindow (castMat (show u+(R-u)=R by omega) (window B (R-u) i)) N hR 0=_
  rw [block_base_cast,block_window_nested]
  simp only [Fin.val_zero,Nat.add_zero]

/-- Full raw consistency transports the SAME fixed-buffer penalty from
any prefix interval to the full block. No normalization of Tr(C) occurs. -/
theorem prefix_penalty_trace (A : σ → Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (ell R n : ℕ)
    (hell : 2≤ell) (hsep : 2*ell+2≤R) (hn : 3≤n) (hfit : R≤n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ fullRawFeasible h n hn) :
    (C*blockWindow (rawBufferPenalty A ell h R hell hsep) (n+1) hfit 0).trace.re=
      (C*rawBufferPenalty A ell h (n+1) hell (by omega)).trace.re := by
  rw [raw_penalty_trace A ell h n hn hell (by omega) C hC]
  simp only [rawBufferPenalty,block_add,Matrix.mul_add,Matrix.trace_add,Complex.add_re,BL,BR]
  simp_rw [nested_block_zero,nested_physical_window]
  simp only [Fin.val_zero,Nat.add_zero]
  simp_rw [block_pairing_constant (excitedProjection A ell) n (by omega) C hC.2.2,
    physical_pairing_constant h n hn C hC.2.2,hC.2.1]
  norm_num <;> ring

#print axioms block_add
#print axioms nested_block_zero
#print axioms prefix_penalty_trace
end B22Continuation.MPSNestedPenaltyTrace
