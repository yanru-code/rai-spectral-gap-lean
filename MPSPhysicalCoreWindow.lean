import MPSArbitraryCoreCPCompression
import MPSCenteredBlockPlacement
import MPSPeriodicWindowGeometry

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSArbitraryCoreCPCompression B22Continuation.MPSTwoBufferPhysicalCompression
open B22Continuation.MPSPhysicalEndpointCompression B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSPeriodicWindowGeometry
open B22Continuation.MPSTensorBlockPlacement B22Continuation.MPSPaddingTransport
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Literal physical word [left endpoint, core, right endpoint], put into
the core-first ordering used by the amplified endpoint CP map. -/
def effectiveWordOrder (k : ℕ) : Word σ (k+2) ≃ (Word σ k×(σ×σ)) :=
  ((firstSplit (k+1)).trans (Equiv.prodCongr (Equiv.refl σ) (lastSplit k))).trans
    { toFun := fun z => (z.2.1,(z.1,z.2.2))
      invFun := fun z => (z.2.1,(z.1,z.2.2))
      left_inv := fun z => by rcases z with ⟨a,w,c⟩; rfl
      right_inv := fun z => by rcases z with ⟨w,a,c⟩; rfl }

theorem physicalExtension_entry (j k : ℕ)
    (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ)
    (u v : Word σ ((j+1)+(k+(j+1)))) :
    physicalExtension j k X u v=
      if Fin.init (tripleSplit (j+1) k u).1.1=Fin.init (tripleSplit (j+1) k v).1.1 ∧
          Fin.tail (tripleSplit (j+1) k u).2=Fin.tail (tripleSplit (j+1) k v).2 then
        X ((tripleSplit (j+1) k u).1.2,
            ((tripleSplit (j+1) k u).1.1 (Fin.last j),(tripleSplit (j+1) k u).2 0))
          ((tripleSplit (j+1) k v).1.2,
            ((tripleSplit (j+1) k v).1.1 (Fin.last j),(tripleSplit (j+1) k v).2 0)) else 0 := by
  simp [physicalExtension,physicalEndpointCore,lastEndpoint,firstEndpoint,
    Matrix.sum_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Matrix.single,Matrix.of_apply,coreSlice,lastSplit,firstSplit,
    Fintype.sum_prod_type,ite_and,apply_ite,mul_ite,ite_mul]
  split_ifs <;> simp_all

theorem blockWindow_entry {s N : ℕ} (O : Matrix (Word σ s) (Word σ s) ℂ)
    (hs : s≤N) (i : Fin (N-s+1)) (u v : Word σ N) :
    blockWindow O N hs i u v=
      if OutsideEqual s i.val u v then
        O (segmentWord i.val s (by have:=i.isLt; omega) u)
          (segmentWord i.val s (by have:=i.isLt; omega) v) else 0 := by
  let e : s+(N-s)=N := by omega
  rw [blockWindow,castMat_entry,window_entry]
  have ht (w : Word σ N) :
      segmentWord (N:=s+(N-s)) i.val s (by have:=i.isLt; omega) (fun q => w (Fin.cast e q))=
        segmentWord i.val s (by have:=i.isLt; omega) w := by funext q; rfl
  have ho : OutsideEqual s i.val (fun q => u (Fin.cast e q)) (fun q => v (Fin.cast e q)) ↔
      OutsideEqual s i.val u v := by
    constructor
    · intro h q hq; exact h (Fin.cast e.symm q) hq
    · intro h q hq; exact h (Fin.cast e q) hq
  simp only [ho,ht]

theorem buffer_coordinates (j k : ℕ) (u : Word σ ((j+1)+(k+(j+1)))) :
    Fin.init (tripleSplit (j+1) k u).1.1=takeWord j (by omega) u ∧
    Fin.tail (tripleSplit (j+1) k u).2=segmentWord (j+k+2) j (by omega) u ∧
    effectiveWordOrder k (segmentWord j (k+2) (by omega) u)=
      ((tripleSplit (j+1) k u).1.2,
        ((tripleSplit (j+1) k u).1.1 (Fin.last j),(tripleSplit (j+1) k u).2 0)) := by
  constructor
  · rfl
  constructor
  · funext i
    apply congrArg u
    apply Fin.ext
    simp [tripleSplit,Fin.appendEquiv,segmentWord,Fin.tail]
    omega
  · apply Prod.ext
    · funext i
      apply congrArg u
      apply Fin.ext
      simp [effectiveWordOrder,firstSplit,lastSplit,tripleSplit,Fin.appendEquiv,segmentWord]
      omega
    · apply Prod.ext
      · apply congrArg u
        apply Fin.ext
        simp [effectiveWordOrder,firstSplit,lastSplit,tripleSplit,Fin.appendEquiv,segmentWord]
      · apply congrArg u
        apply Fin.ext
        simp [effectiveWordOrder,firstSplit,lastSplit,tripleSplit,Fin.appendEquiv,segmentWord]
        omega

theorem buffer_outside_iff (j k : ℕ) (u v : Word σ ((j+1)+(k+(j+1)))) :
    OutsideEqual (k+2) j u v ↔
      takeWord j (by omega) u=takeWord j (by omega) v ∧
      segmentWord (j+k+2) j (by omega) u=segmentWord (j+k+2) j (by omega) v := by
  constructor
  · intro h
    constructor
    · funext i; exact h ⟨i.val,by omega⟩ (Or.inl i.isLt)
    · funext i; exact h ⟨j+k+2+i.val,by omega⟩ (Or.inr (by simp; omega))
  · rintro ⟨hl,hr⟩ i (hi | hi)
    · exact congrFun hl ⟨i.val,hi⟩
    · have hv := congrFun hr ⟨i.val-(j+k+2),by have:=i.isLt; omega⟩
      have he : j+k+2+(i.val-(j+k+2))=i.val := by omega
      simpa only [segmentWord,he] using hv

/-- This is a genuine contiguous physical window, not an assumed separable
H_eff. BOTH interfaces occur at sites j and j+k+1. -/
theorem physicalExtension_is_contiguous_window (j k : ℕ)
    (X : Matrix (Word σ k×(σ×σ)) (Word σ k×(σ×σ)) ℂ) :
    physicalExtension j k X=
      blockWindow (X.submatrix (effectiveWordOrder k) (effectiveWordOrder k))
        ((j+1)+(k+(j+1))) (by omega) ⟨j,by omega⟩ := by
  ext u v
  rw [physicalExtension_entry,blockWindow_entry]
  have hu := buffer_coordinates j k u
  have hv := buffer_coordinates j k v
  simp only [Fin.val_mk,Matrix.submatrix_apply,hu.1,hv.1,hu.2.1,hv.2.1,
    hu.2.2,hv.2.2,buffer_outside_iff]

#print axioms effectiveWordOrder
#print axioms physicalExtension_entry
#print axioms blockWindow_entry
#print axioms buffer_coordinates
#print axioms buffer_outside_iff
#print axioms physicalExtension_is_contiguous_window
end B22Continuation.MPSPhysicalCoreWindow
