import MPSActualOBCLocalConvergence

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSDisjointPadding
open B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSLocalStateFunctionals B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSCenteredMarginalChannels
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSParityCenteredOBC
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

def blockWindow {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ) (R : ℕ) (hs : s≤R)
    (i : Fin (R-s+1)) : Matrix (Word σ R) (Word σ R) ℂ :=
  castMat (show s+(R-s)=R by omega) (window v (R-s) i)

theorem block_transport {s R S : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (he : R=S) (hs : s≤R) (i : Fin (R-s+1)) :
    castMat he (blockWindow v R hs i)=blockWindow v S (by omega) ⟨i.val,by omega⟩ := by
  cases he; rfl

theorem block_cast_window {s R k : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (e : s+k=R) (i : Fin (k+1)) :
    castMat e (window v k i)=blockWindow v R (by omega) ⟨i.val,by omega⟩ := by
  have hk : k=R-s := by omega
  have hh := window_cast_count v hk i
  have hi : (⟨i.val,by omega⟩ : Fin (R-s+1))=Fin.cast (congrArg (fun z => z+1) hk) i := by
    apply Fin.ext; rfl
  unfold blockWindow
  rw [hi,← hh,castMat_trans]

theorem block_right_pad {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (R d : ℕ) (hs : s≤R) (i : Fin (R-s+1)) :
    rightPad (blockWindow v R hs i) d=blockWindow v (R+d) (by omega) ⟨i.val,by omega⟩ := by
  let e : s+(R-s)=R := by omega
  let er : s+(R-s+d)=R+d := by omega
  calc
    _ = castMat (congrArg (fun z => z+d) e) (rightPad (window v (R-s) i) d) :=
      (rightPad_cast_base e (window v (R-s) i) d).symm
    _ = castMat er (castMat (Nat.add_assoc s (R-s) d) (rightPad (window v (R-s) i) d)) := by
      rw [castMat_trans]
    _ = castMat er (window v (R-s+d) (i.castLE (by omega))) := by rw [rightPad_window]
    _ = _ := block_cast_window v er _

theorem block_left_pad {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (R d : ℕ) (hs : s≤R) (i : Fin (R-s+1)) :
    leftPad (blockWindow v R hs i) d=blockWindow v (R+d) (by omega) ⟨i.val+d,by omega⟩ := by
  let e : s+(R-s)=R := by omega
  let er : s+(R-s+d)=R+d := by omega
  calc
    _ = castMat (congrArg (fun z => z+d) e) (leftPad (window v (R-s) i) d) :=
      (leftPad_cast_base e (window v (R-s) i) d).symm
    _ = castMat er (castMat (Nat.add_assoc s (R-s) d) (leftPad (window v (R-s) i) d)) := by
      rw [castMat_trans]
    _ = castMat er (window v (R-s+d) ⟨i.val+d,by omega⟩) := by rw [leftPad_window]
    _ = _ := block_cast_window v er _

theorem block_center_step {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (n : ℕ) (hs : s≤n+n+1) (i : Fin (n+n+1-s+1)) :
    algebraEmbed n (blockWindow v (n+n+1) hs i)=
      blockWindow v ((n+1)+(n+1)+1) (by omega) ⟨i.val+1,by omega⟩ := by
  have hr := block_right_pad v (n+n+1) 1 hs i
  simp only [rightPad] at hr
  have hl := block_left_pad v ((n+n+1)+1) 1 (by omega) ⟨i.val,by omega⟩
  simp only [leftPad] at hl
  rw [algebraEmbed,hr,hl,block_transport]

theorem transition_block {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (n r : ℕ) (hn : n≤r) (hs : s≤n+n+1) (i : Fin (n+n+1-s+1)) :
    transition n r hn (blockWindow v (n+n+1) hs i)=
      blockWindow v (r+r+1) (by omega) ⟨i.val+(r-n),by omega⟩ := by
  induction r,hn using Nat.le_induction with
  | base => simp
  | succ r hn ih =>
    rw [transition_step n r hn]
    change centeredHom r (transition n r hn (blockWindow v (n+n+1) hs i))=_
    rw [ih,centeredHom_apply,block_center_step]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk]
    omega

/-- Exact original-word placement of every finite block, both OBC parities.
This is the missing bridge between fixed local observables and moving centers. -/
theorem centeredInOBC_block {s : ℕ} (v : Matrix (Word σ s) (Word σ s) ℂ)
    (R : ℕ) (hR : 1≤R) (n : ℕ) (hn : n≤radius R)
    (hs : s≤n+n+1) (i : Fin (n+n+1-s+1)) :
    centeredInOBC R hR n hn (blockWindow v (n+n+1) hs i)=
      blockWindow v R (by rcases radius_parity R hR with he | he <;> omega)
        ⟨i.val+(radius R-n),by rcases radius_parity R hR with he | he <;> omega⟩ := by
  unfold centeredInOBC
  split_ifs with ho
  · rw [transition_block,block_transport]
  · rw [transition_block]
    have hr := block_right_pad v (radius R+radius R+1) 1 (by omega) ⟨i.val+(radius R-n),by omega⟩
    simp only [rightPad] at hr
    rw [hr,block_transport]

#print axioms block_cast_window
#print axioms block_center_step
#print axioms transition_block
#print axioms centeredInOBC_block
end B22Continuation.MPSCenteredBlockPlacement
