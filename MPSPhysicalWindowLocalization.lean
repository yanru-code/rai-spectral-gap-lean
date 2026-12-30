import MPSPhysicalCutDecomposition

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSDisjointPadding
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem window_cast_count {s k l : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ)
    (he : k=l) (i : Fin (k+1)) :
    castMat (congrArg (fun v => s+v) he) (window h k i)=
      window h l (Fin.cast (congrArg (fun v => v+1) he) i) := by cases he; rfl

theorem physical_cast_window (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (R k : ℕ) (he : 2+k=R) (i : Fin (k+1)) :
    castMat he (window h k i)=physicalWindow h R (by omega) ⟨i.val,by omega⟩ := by
  have hk : k=R-2 := by omega
  have hh := window_cast_count h hk i
  have hi : (⟨i.val,by omega⟩ : Fin (R-2+1))=Fin.cast (congrArg (fun v => v+1) hk) i := by
    apply Fin.ext; rfl
  unfold physicalWindow
  rw [hi,← hh,castMat_trans]

theorem physicalWindow_transport (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {R T : ℕ} (he : R=T) (hR : 2 ≤ R) (i : Fin (R-2+1)) :
    castMat he (physicalWindow h R hR i)=physicalWindow h T (by omega) ⟨i.val,by omega⟩ := by
  cases he
  rfl

theorem rightPad_cast_base {n m : ℕ} (he : n=m) (B : Matrix (Word σ n) (Word σ n) ℂ) (p : ℕ) :
    castMat (congrArg (fun v => v+p) he) (rightPad B p)=rightPad (castMat he B) p := by cases he; rfl

theorem leftPad_cast_base {n m : ℕ} (he : n=m) (B : Matrix (Word σ n) (Word σ n) ℂ) (p : ℕ) :
    castMat (congrArg (fun v => v+p) he) (leftPad B p)=leftPad (castMat he B) p := by cases he; rfl

/-- Physical local terms in a prefix are the literal right padded prefix terms. -/
theorem physicalWindow_prefix_pad (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (ell d : ℕ) (hell : 2 ≤ ell) (j : Fin (ell-2+1)) :
    rightPad (physicalWindow h ell hell j) d=
      physicalWindow h (ell+d) (by omega) ⟨j.val,by omega⟩ := by
  let e : 2+(ell-2)=ell := by omega
  let er : 2+(ell-2+d)=ell+d := by omega
  calc
    _ = castMat (congrArg (fun v => v+d) e) (rightPad (window h (ell-2) j) d) := by
      exact (rightPad_cast_base e (window h (ell-2) j) d).symm
    _ = castMat er (castMat (Nat.add_assoc 2 (ell-2) d) (rightPad (window h (ell-2) j) d)) := by
      rw [castMat_trans]
    _ = castMat er (window h (ell-2+d) (j.castLE (by omega))) := by rw [rightPad_window]
    _ = _ := physical_cast_window h (ell+d) (ell-2+d) er _

/-- Physical local terms in a suffix are the literal left padded suffix terms. -/
theorem physicalWindow_suffix_pad (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (ell d : ℕ) (hell : 2 ≤ ell) (j : Fin (ell-2+1)) :
    leftPad (physicalWindow h ell hell j) d=
      physicalWindow h (ell+d) (by omega) ⟨j.val+d,by omega⟩ := by
  let e : 2+(ell-2)=ell := by omega
  let er : 2+(ell-2+d)=ell+d := by omega
  calc
    _ = castMat (congrArg (fun v => v+d) e) (leftPad (window h (ell-2) j) d) := by
      exact (leftPad_cast_base e (window h (ell-2) j) d).symm
    _ = castMat er (castMat (Nat.add_assoc 2 (ell-2) d) (leftPad (window h (ell-2) j) d)) := by
      rw [castMat_trans]
    _ = castMat er (window h (ell-2+d) ⟨j.val+d,by omega⟩) := by rw [leftPad_window]
    _ = _ := physical_cast_window h (ell+d) (ell-2+d) er _

/-- A local term supported beyond the prefix commutes with every prefix operator. -/
theorem prefix_physical_commute (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (ell d : ℕ) (hd : 2 ≤ d) (B : Matrix (Word σ ell) (Word σ ell) ℂ)
    (j : Fin (d-2+1)) :
    rightPad B d*physicalWindow h (ell+d) (by omega) ⟨j.val+ell,by omega⟩=
      physicalWindow h (ell+d) (by omega) ⟨j.val+ell,by omega⟩*rightPad B d := by
  have he := congrArg (castMat (Nat.add_comm d ell)) (physicalWindow_suffix_pad h d ell hd j)
  rw [physicalWindow_transport] at he
  have hc := rightPad_leftPad_commute B (physicalWindow h d hd j)
  rwa [he] at hc

#print axioms physical_cast_window
#print axioms physicalWindow_transport
#print axioms physicalWindow_prefix_pad
#print axioms physicalWindow_suffix_pad
#print axioms prefix_physical_commute
end B22Continuation.MPSPhysicalWindowLocalization
