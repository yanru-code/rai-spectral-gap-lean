import MPSPeriodicSeamLocality
import MPSCenteredBlockPlacement

noncomputable section
open Matrix
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSDisjointPhysicalWindows
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSDisjointPadding
open B22Continuation.MPSPhysicalWindowLocalization B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSRightBufferBound
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem block_before_bond (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {k : ℕ} (O : Matrix (Word σ k) (Word σ k) ℂ)
    (ell d : ℕ) (hk : k≤ell) (hd : 2≤d)
    (i : Fin (ell-k+1)) (j : Fin (d-2+1)) :
    blockWindow O (ell+d) (by omega) ⟨i.val,by have:=i.isLt; omega⟩ *
      physicalWindow h (ell+d) (by omega) ⟨j.val+ell,by have:=j.isLt; omega⟩=
    physicalWindow h (ell+d) (by omega) ⟨j.val+ell,by have:=j.isLt; omega⟩ *
      blockWindow O (ell+d) (by omega) ⟨i.val,by have:=i.isLt; omega⟩ := by
  rw [← block_right_pad O ell d hk i]
  exact prefix_physical_commute h ell d hd _ j

theorem bond_before_block (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {k : ℕ} (O : Matrix (Word σ k) (Word σ k) ℂ)
    (ell d : ℕ) (he : 2≤ell) (hk : k≤d)
    (i : Fin (ell-2+1)) (j : Fin (d-k+1)) :
    physicalWindow h (ell+d) (by omega) ⟨i.val,by have:=i.isLt; omega⟩ *
      blockWindow O (ell+d) (by omega) ⟨j.val+ell,by have:=j.isLt; omega⟩=
    blockWindow O (ell+d) (by omega) ⟨j.val+ell,by have:=j.isLt; omega⟩ *
      physicalWindow h (ell+d) (by omega) ⟨i.val,by have:=i.isLt; omega⟩ := by
  have hc := rightPad_leftPad_commute (physicalWindow h ell he i) (blockWindow O d hk j)
  rw [physicalWindow_prefix_pad,block_left_pad,block_transport] at hc
  exact hc

/-- Exact support locality for the actual physical Hamiltonian windows.
Both disjoint sides are included; no asymptotic or probabilistic premise. -/
theorem disjoint_bond_block (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {k : ℕ} (O : Matrix (Word σ k) (Word σ k) ℂ)
    (N : ℕ) (hN : 2≤N) (hk : k≤N) (i : Fin (N-k+1)) (j : Fin (N-2+1))
    (hdis : (j.val + 2 ≤ i.val) ∨ (i.val + k ≤ j.val)) :
    physicalWindow h N hN j*blockWindow O N hk i=blockWindow O N hk i*physicalWindow h N hN j := by
  rcases hdis with hleft | hright
  · let ell := i.val
    let d := N-ell
    have hi := i.isLt
    have hj := j.isLt
    have ht : ell+d=N := by dsimp [ell,d]; omega
    have hd : k≤d := by dsimp [ell,d]; omega
    let j0 : Fin (d-k+1) := ⟨0,by omega⟩
    let i0 : Fin (ell-2+1) := ⟨j.val,by dsimp [ell]; omega⟩
    have hc := congrArg (castMat ht) (bond_before_block h O ell d (by dsimp [ell]; omega) hd i0 j0)
    simp only [MPSBufferProjectionAlgebra.castMat_mul,physicalWindow_transport,block_transport] at hc
    convert hc using 1 <;> congr 2 <;> apply Fin.ext <;> dsimp [i0,j0,ell] <;> omega
  · let ell := i.val+k
    let d := N-ell
    have hi := i.isLt
    have hj := j.isLt
    have ht : ell+d=N := by dsimp [ell,d]; omega
    have hd : 2≤d := by dsimp [ell,d]; omega
    let i0 : Fin (ell-k+1) := ⟨i.val,by dsimp [ell]; omega⟩
    let j0 : Fin (d-2+1) := ⟨j.val-ell,by dsimp [ell,d]; omega⟩
    have hc := congrArg (castMat ht) (block_before_bond h O ell d (by dsimp [ell]; omega) hd i0 j0)
    simp only [MPSBufferProjectionAlgebra.castMat_mul,physicalWindow_transport,block_transport] at hc
    convert hc.symm using 1 <;> congr 2 <;> apply Fin.ext <;> dsimp [i0,j0,ell] <;> omega

#print axioms block_before_bond
#print axioms bond_before_block
#print axioms disjoint_bond_block
end B22Continuation.MPSDisjointPhysicalWindows
