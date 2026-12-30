import MPSFiniteOutsideFF
import MPSPeriodicBlockRotation

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicCoreCoordinates
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSFiniteCorePhysical B22Continuation.MPSFiniteOutsidePhysical
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicWindowGeometry
open B22Continuation.MPSPhysicalCoreWindow B22Continuation.MPSPeriodicCertificatePlacement
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSTensorBlockPlacement
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem rotate_last_zero (N : ℕ) (hN : 2≤N) (u : Word σ N) :
    rotateWord N hN ⟨N-1,by omega⟩ u ⟨0,by omega⟩=u ⟨N-1,by omega⟩ := by
  letI : NeZero N := ⟨by omega⟩
  change u ((⟨N-1,by omega⟩ : Fin N)+⟨0,by omega⟩)=_
  congr 1
  apply Fin.ext
  rw [Fin.val_add]
  simp [Nat.mod_eq_of_lt (show N-1<N by omega)]

theorem rotate_last_positive (N : ℕ) (hN : 2≤N) (u : Word σ N) (i : Fin N) (hi : 0 < i.val) :
    rotateWord N hN ⟨N-1,by omega⟩ u i=u ⟨i.val-1,by have:=i.isLt;omega⟩ := by
  letI : NeZero N := ⟨by omega⟩
  change u ((⟨N-1,by omega⟩ : Fin N)+i)=_
  apply congrArg u
  apply Fin.ext
  rw [Fin.val_add]
  change (N-1+i.val)%N=i.val-1
  rw [show N-1+i.val=N+(i.val-1) by omega,Nat.add_mod]
  simp [Nat.mod_eq_of_lt (show i.val-1<N by have:=i.isLt;omega)]

def coreData (j k : ℕ) (u : Word σ (k+(j+2))) : Word σ k×(σ×σ) :=
  (takeWord k (by omega) u,(u ⟨k+(j+2)-1,by omega⟩,u ⟨k,by omega⟩))

def middleWord (j k : ℕ) (u : Word σ (k+(j+2))) : Word σ j :=
  segmentWord (k+1) j (by omega) u

theorem finite_core_coordinates (j k : ℕ) (u : Word σ (k+(j+2))) :
    coreOutsideEquiv j ((Fin.appendEquiv k (j+2)).symm u)=(coreData j k u,middleWord j k u) := by
  apply Prod.ext
  · apply Prod.ext
    · funext i
      apply congrArg u
      apply Fin.ext
      simp [coreOutsideEquiv,outsideSplit,outsideReorder,firstSplit,lastSplit,Fin.appendEquiv,coreData,takeWord]
    · apply Prod.ext
      · apply congrArg u
        apply Fin.ext
        simp [coreOutsideEquiv,outsideSplit,outsideReorder,firstSplit,lastSplit,Fin.appendEquiv,coreData]
        <;> omega
      · apply congrArg u
        apply Fin.ext
        simp [coreOutsideEquiv,outsideSplit,outsideReorder,firstSplit,lastSplit,Fin.appendEquiv,coreData]
  · funext i
    apply congrArg u
    apply Fin.ext
    simp [coreOutsideEquiv,outsideSplit,outsideReorder,firstSplit,lastSplit,Fin.appendEquiv,middleWord,segmentWord]
    <;> omega

theorem rotated_core_coordinates (j k : ℕ) (u : Word σ (k+(j+2))) :
    effectiveWordOrder k (segmentWord 0 (k+2) (by omega)
      (rotateWord (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩ u))=coreData j k u := by
  have hcore (w : Word σ (k+2)) (i : Fin k) :
      (effectiveWordOrder k w).1 i=w ⟨i.val+1,by have:=i.isLt;omega⟩ := by
    apply congrArg w
    apply Fin.ext
    simp [effectiveWordOrder,firstSplit,lastSplit]
    <;> omega
  have hright (w : Word σ (k+2)) : (effectiveWordOrder k w).2.2=w ⟨k+1,by omega⟩ := by
    apply congrArg w
    apply Fin.ext
    simp [effectiveWordOrder,firstSplit,lastSplit]
    <;> omega
  apply Prod.ext
  · funext i
    rw [hcore]
    simp only [segmentWord,coreData,takeWord,Nat.zero_add]
    rw [rotate_last_positive _ _ _ _ (by simp only [Fin.val_mk];omega)]
    congr 1
  · apply Prod.ext
    · change rotateWord (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩ u ⟨0,by omega⟩=u _
      exact rotate_last_zero _ _ _
    · rw [hright]
      simp only [segmentWord,coreData,Nat.zero_add]
      rw [rotate_last_positive _ _ _ _ (by simp only [Fin.val_mk];omega)]
      congr 1

theorem rotated_middle_iff (j k : ℕ) (u v : Word σ (k+(j+2))) :
    OutsideEqual (k+2) 0
      (rotateWord (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩ u)
      (rotateWord (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩ v) ↔
      middleWord j k u=middleWord j k v := by
  constructor
  · intro he
    funext i
    have hi := i.isLt
    have ht := he ⟨k+2+i.val,by omega⟩ (Or.inr (by simp only [Nat.zero_add,Fin.val_mk];omega))
    rw [rotate_last_positive _ _ _ _ (by simp only [Fin.val_mk];omega),
      rotate_last_positive _ _ _ _ (by simp only [Fin.val_mk];omega)] at ht
    change u ⟨k+1+i.val,by omega⟩=v ⟨k+1+i.val,by omega⟩
    convert ht using 1 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_mk] <;> omega
  · intro he i hi
    have hi' : k+2 ≤ i.val := by rcases hi with hi | hi <;> omega
    have hib := i.isLt
    have ht := congrFun he ⟨i.val-(k+2),by omega⟩
    rw [rotate_last_positive _ _ _ _ (by omega),rotate_last_positive _ _ _ _ (by omega)]
    change u ⟨i.val-1,by omega⟩=v ⟨i.val-1,by omega⟩
    change u ⟨k+1+(i.val-(k+2)),by omega⟩=v ⟨k+1+(i.val-(k+2)),by omega⟩ at ht
    convert ht using 1 <;> congr 1 <;> apply Fin.ext <;> simp only [Fin.val_mk] <;> omega

theorem physical_effective_entry (j k : ℕ) (O : Matrix (Word σ (k+2)) (Word σ (k+2)) ℂ)
    (u v : Word σ (k+(j+2))) :
    physicalObservable j k (O.submatrix (effectiveWordOrder k).symm (effectiveWordOrder k).symm) u v=
      O ((effectiveWordOrder k).symm (coreData j k u)) ((effectiveWordOrder k).symm (coreData j k v))*
        (if middleWord j k u=middleWord j k v then 1 else 0) := by
  simp only [physicalObservable,coreObservable,Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  rw [finite_core_coordinates,finite_core_coordinates]
  rw [Matrix.one_apply]

/-- Exact arbitrary observable identification; the periodic placement wraps
across the true last/first seam with the original endpoint order. -/
theorem physical_effective_periodic (j k : ℕ) (O : Matrix (Word σ (k+2)) (Word σ (k+2)) ℂ) :
    physicalObservable j k (O.submatrix (effectiveWordOrder k).symm (effectiveWordOrder k).symm)=
      periodicPlacement O (k+(j+2)) (by omega) (by omega) ⟨k+(j+2)-1,by omega⟩ := by
  ext u v
  rw [physical_effective_entry,periodicPlacement,Matrix.submatrix_apply,blockWindow_entry]
  simp only [Fin.val_zero,rotated_middle_iff]
  have hs (w : Word σ (k+(j+2))) : segmentWord 0 (k+2) (by omega)
      (rotateWord (k+(j+2)) (by omega) ⟨k+(j+2)-1,by omega⟩ w)=
        (effectiveWordOrder k).symm (coreData j k w) := by
    exact (effectiveWordOrder k).injective (by rw [rotated_core_coordinates,Equiv.apply_symm_apply])
  rw [hs,hs]
  split_ifs <;> simp

#print axioms rotate_last_zero
#print axioms rotate_last_positive
#print axioms finite_core_coordinates
#print axioms rotated_core_coordinates
#print axioms rotated_middle_iff
#print axioms physical_effective_entry
#print axioms physical_effective_periodic
end B22Continuation.MPSPeriodicCoreCoordinates
