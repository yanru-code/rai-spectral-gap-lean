import MPSPeriodicCoreCoordinates

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicBlockBondSum
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSOpenAtLength
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSPeriodicCertificatePlacement B22Continuation.MPSPeriodicBlockRotation
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSPeriodicWindowGeometry B22Continuation.MPSTensorBlockPlacement
open B22Continuation.MPSFiniteOutsideFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem periodicPlacement_cast {r s : ℕ} (e : r=s) (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hs : s≤N) (i : Fin N) :
    periodicPlacement (castMat e B) N hN hs i=periodicPlacement B N hN (by omega) i := by
  cases e
  rfl

theorem periodicPlacement_sum {r : ℕ} {a : Type*} [Fintype a]
    (B : a → Matrix (Word σ r) (Word σ r) ℂ) (N : ℕ) (hN : 2≤N) (hr : r≤N) (i : Fin N) :
    periodicPlacement (∑ t,B t) N hN hr i=∑ t,periodicPlacement (B t) N hN hr i := by
  ext u v
  simp only [periodicPlacement,blockWindow_sum,Matrix.sum_apply,Matrix.submatrix_apply]

theorem periodicPlacement_bond (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (i : Fin N) :
    periodicPlacement h N hN hN i=periodicBond h N hN i := by
  simp only [periodicPlacement,blockWindow,window_zero,periodicBond]

theorem periodic_open_bond_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (R N : ℕ) (hR : 2≤R) (hN : 2≤N) (hfit : R≤N) (i : Fin N) :
    periodicPlacement (openAt h R hR) N hN hfit i=
      ∑ t : Fin (R-2+1),periodicBond h N hN (i+⟨t.val,by have:=t.isLt;omega⟩) := by
  change periodicPlacement (castMat (show 2+(R-2)=R by omega) (openHamiltonian h (R-2))) N hN hfit i=_
  rw [periodicPlacement_cast,openHamiltonian,periodicPlacement_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [periodic_internal_window h (R-2) t N hN (by omega) i (by have:=t.isLt;omega),periodicPlacement_bond]

theorem suffix_tensor_block {q : ℕ} (B : Matrix (Word σ q) (Word σ q) ℂ) (k : ℕ) :
    ((1 : Matrix (Word σ k) (Word σ k) ℂ) ⊗ₖ B).submatrix
      (Fin.appendEquiv k q).symm (Fin.appendEquiv k q).symm=
        blockWindow B (k+q) (by omega) ⟨k,by omega⟩ := by
  ext u v
  have ho : OutsideEqual q k u v ↔ takeWord k (by omega) u=takeWord k (by omega) v := by
    constructor
    · intro he
      funext t
      exact he ⟨t.val,by have:=t.isLt;omega⟩ (Or.inl t.isLt)
    · intro he t ht
      have ht' : t.val < k := by rcases ht with ht | ht <;> have:=t.isLt <;> omega
      exact congrFun he ⟨t.val,ht'⟩
  have hh (w : Word σ (k+q)) : ((Fin.appendEquiv k q).symm w).1=takeWord k (by omega) w := by
    funext t
    rfl
  have hs (w : Word σ (k+q)) : ((Fin.appendEquiv k q).symm w).2=segmentWord k q (by omega) w := by
    funext t
    rfl
  rw [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hh,hh,hs,hs,Matrix.one_apply,blockWindow_entry]
  simp only [Fin.val_mk,ho]
  split_ifs <;> simp

theorem outside_internal_periodic (h : Matrix (Word σ 2) (Word σ 2) ℂ) (j k : ℕ) :
    outsideInternal h j k=periodicPlacement (openAt h (j+2) (by omega))
      (k+(j+2)) (by omega) (by omega) ⟨k,by omega⟩ := by
  rw [outsideInternal,suffix_tensor_block]
  exact (rotated_prefix_block _ _ (by omega) (by omega) ⟨k,by omega⟩ (by simp only [Fin.val_mk];omega)).symm

#print axioms periodicPlacement_cast
#print axioms periodicPlacement_sum
#print axioms periodicPlacement_bond
#print axioms periodic_open_bond_sum
#print axioms suffix_tensor_block
#print axioms outside_internal_periodic
end B22Continuation.MPSPeriodicBlockBondSum
