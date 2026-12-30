import MPSPhysicalCoreWindow
import MPSPhysicalGNSPreparation

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSArbitraryCoreCPCompression
open B22Continuation.MPSTwoBufferPhysicalCompression B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSLocalParent
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSOpenAtLength
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSGroundProjection
open B22Continuation.MPSActualEndpointMixing B22Continuation.MPSFiniteChoiAmplification
open B22Continuation.MPSPairedChannelOrder B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSActualOuterTrace B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSDisjointPadding
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem window_window {s : ℕ} (O : Matrix (Word σ s) (Word σ s) ℂ)
    (k : ℕ) (i : Fin (k+1)) : ∀ p (q : Fin (p+1)),
      castMat (Nat.add_assoc s k p) (window (window O k i) p q)=
        window O (k+p) ⟨i.val+q.val,by omega⟩ := by
  intro p
  induction p with
  | zero =>
    intro q
    have hq : q=0 := by apply Fin.ext; have:=q.isLt; omega
    subst q
    rfl
  | succ p ih =>
    intro q
    refine Fin.cases ?_ (fun q' => ?_) q
    · rw [window_zero]
      exact (rightPad_window O k i (p+1)).trans (congrArg (window O (k+(p+1))) (Fin.ext rfl))
    · rw [window_succ]
      change castMat (congrArg Nat.succ (Nat.add_assoc s k p))
        (embedLeft (window (window O k i) p q'))= _
      rw [castMat_embedLeft (Nat.add_assoc s k p),ih]
      change embedLeft (window O (k+p) ⟨i.val+q'.val,by omega⟩)=window O (k+p+1) _
      rw [← window_succ O (k+p)]
      congr 1 <;> first | omega | (apply Fin.ext; simp only [Fin.val_succ,Fin.val_mk]; omega)

theorem blockWindow_sum {s N : ℕ} {ι : Type*} [Fintype ι]
    (O : ι → Matrix (Word σ s) (Word σ s) ℂ) (hs : s≤N) (i : Fin (N-s+1)) :
    blockWindow (∑ a,O a) N hs i=∑ a,blockWindow (O a) N hs i := by
  simp only [blockWindow,← placementHom_apply,map_sum,castMat_sum]

theorem window_cast_base {s t : ℕ} (e : s=t) (O : Matrix (Word σ s) (Word σ s) ℂ)
    (p : ℕ) (q : Fin (p+1)) :
    castMat (congrArg (fun n => n+p) e) (window O p q)=window (castMat e O) p q := by
  cases e
  rfl

theorem block_physicalWindow (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n N : ℕ) (hn : 2≤n) (hN : n≤N)
    (i : Fin (n-2+1)) (q : Fin (N-n+1)) :
    blockWindow (physicalWindow h n hn i) N hN q=
      physicalWindow h N (by omega) ⟨i.val+q.val,by omega⟩ := by
  let e : 2+(n-2)=n := by omega
  let f : 2+(n-2+(N-n))=N := by omega
  have hb := congrArg (castMat f) (window_window h (n-2) i (N-n) q)
  have hc : castMat f (castMat (Nat.add_assoc 2 (n-2) (N-n))
      (window (window h (n-2) i) (N-n) q))=
      blockWindow (physicalWindow h n hn i) N hN q := by
    unfold blockWindow physicalWindow
    have he := window_cast_base e (window h (n-2) i) (N-n) q
    simp only [← he,castMat_trans]
  rw [hc,physical_cast_window] at hb
  exact hb

def effectiveInput (h : Matrix (Word σ 2) (Word σ 2) ℂ) (k : ℕ) :=
  (openAt h (k+2) (by omega)).submatrix (effectiveWordOrder k).symm (effectiveWordOrder k).symm

theorem effectiveInput_physical (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    physicalExtension j k (effectiveInput h k)=
      blockWindow (openAt h (k+2) (by omega)) ((j+1)+(k+(j+1))) (by omega) ⟨j,by omega⟩ := by
  rw [physicalExtension_is_contiguous_window]
  congr 1
  ext u v
  simp only [effectiveInput,Matrix.submatrix_apply,Equiv.symm_apply_apply]

theorem effective_window_CP_compression (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    (oldU A rho (j+1) k)ᴴ*
      blockWindow (openAt h (k+2) (by omega)) ((j+1)+(k+(j+1))) (by omega) ⟨j,by omega⟩*
      oldU A rho (j+1) k=
      (amplify (tensorChannel (endpointMap A false j (actualW rho))
        (endpointMap A true j (actualW rho))) (effectiveInput h k)).submatrix coreOrder coreOrder := by
  rw [← effectiveInput_physical]
  exact arbitrary_oldU_CP_compression A rho j k (effectiveInput h k)

#print axioms window_window
#print axioms blockWindow_sum
#print axioms window_cast_base
#print axioms block_physicalWindow
#print axioms effectiveInput_physical
#print axioms effective_window_CP_compression
end B22Continuation.MPSActualInterfaceCompression
