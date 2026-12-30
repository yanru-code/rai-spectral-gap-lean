import MPSPeriodicWindowGeometry
import MPSOBCMarginalFF

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicOBCRestriction
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPaddingTransport
open B22Continuation.MPSPeriodicWindowGeometry B22Continuation.MPSTensorBlockPlacement
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSOBCMarginalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem physicalWindow_entry (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (i : Fin (N-2+1)) (u v : Word σ N) :
    physicalWindow h N hN i u v=
      if OutsideEqual 2 i.val u v then
        h (segmentWord (N:=N) i.val 2 (by have:=i.isLt; omega) u)
          (segmentWord (N:=N) i.val 2 (by have:=i.isLt; omega) v) else 0 := by
  let e : 2+(N-2)=N := by omega
  rw [physicalWindow,castMat_entry,window_entry]
  have hs (w : Word σ N) :
      segmentWord (N:=2+(N-2)) i.val 2 (by have:=i.isLt; omega) (fun j => w (Fin.cast e j))=
        segmentWord (N:=N) i.val 2 (by have:=i.isLt; omega) w := by
    funext j
    rfl
  have ho : OutsideEqual 2 i.val (fun j => u (Fin.cast e j)) (fun j => v (Fin.cast e j)) ↔
      OutsideEqual 2 i.val u v := by
    constructor
    · intro he j hj
      exact he (Fin.cast e.symm j) hj
    · intro he j hj
      exact he (Fin.cast e j) hj
  simp only [ho,hs]

/-- Every non-wrapping periodic bond is exactly the original OBC bond,
with its original coefficient and word order. -/
theorem periodicBond_eq_window (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (i : Fin (N-2+1)) :
    periodicBond h N hN ⟨i.val,by have:=i.isLt; omega⟩=physicalWindow h N hN i := by
  let j : Fin N := ⟨i.val,by have:=i.isLt; omega⟩
  have hj : j.val+2≤N := by have:=i.isLt; dsimp [j]; omega
  have he : periodicBond h N hN j=(physicalWindow h N hN 0).submatrix
      (rotateWord N hN j) (rotateWord N hN j) := by
    simp only [periodicBond,physicalWindow,window_zero]
  change periodicBond h N hN j=_
  rw [he]
  ext u v
  rw [Matrix.submatrix_apply,physicalWindow_entry,physicalWindow_entry]
  simp only [Fin.val_zero,rotate_outside_iff N hN j hj,rotated_first_segment N hN j hj]
  rfl

/-- Positivity forces ALL periodic zero densities into the OBC zero space.
Neither finite-volume ground-state uniqueness nor an MPS kernel match is used. -/
theorem full_periodic_kernel_is_obc_zero (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (N : ℕ) (hN : 2≤N)
    (C : Matrix (Word σ N) (Word σ N) ℂ) (hz : periodicHamiltonian h N hN*C=0) :
    energy h N*C=0 := by
  have hz' : (∑ i : Fin N, periodicBond h N hN i)*C=0 := hz
  have hall := psd_sum_zero_product _ (periodicBond_psd h hh N hN) C hz'
  rw [energy,dif_pos hN,openAt_window_sum,Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← periodicBond_eq_window]
  exact hall _

#print axioms physicalWindow_entry
#print axioms periodicBond_eq_window
#print axioms full_periodic_kernel_is_obc_zero
end B22Continuation.MPSPeriodicOBCRestriction
