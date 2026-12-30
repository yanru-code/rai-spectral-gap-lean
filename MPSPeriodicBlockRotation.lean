import MPSPeriodicCertificatePlacement
import MPSPeriodicWindowGeometry
import MPSPhysicalCoreWindow

noncomputable section
open Matrix
set_option maxHeartbeats 140000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPeriodicBlockRotation
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicWindowGeometry B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSTensorBlockPlacement
open B22Continuation.MPSPeriodicCertificatePlacement B22Continuation.MPSCoreInterfaceEnergyLocalization
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem rotate_outside_range (r N : ℕ) (hN : 2≤N) (i : Fin N) (hi : i.val+r≤N)
    (u v : Word σ N) :
    OutsideEqual r 0 (rotateWord N hN i u) (rotateWord N hN i v) ↔ OutsideEqual r i.val u v := by
  constructor
  · intro he j hj
    rcases hj with hj | hj
    · let k : Fin N := ⟨N+j.val-i.val,by omega⟩
      have hk : r≤k.val := by dsimp [k]; omega
      have heq : i+k=j := by
        apply Fin.ext
        rw [Fin.val_add]
        have heq : i.val+k.val=N+j.val := by dsimp [k]; omega
        rw [heq,Nat.add_mod]
        simp [Nat.mod_eq_of_lt j.isLt]
      have hv := he k (Or.inr (by simpa only [Nat.zero_add] using hk))
      change u (i+k)=v (i+k) at hv
      rwa [heq] at hv
    · let k : Fin N := ⟨j.val-i.val,by omega⟩
      have hk : r≤k.val := by dsimp [k]; omega
      have heq : i+k=j := by
        apply Fin.ext
        rw [Fin.val_add]
        have heq : i.val+k.val=j.val := by dsimp [k]; omega
        rw [heq,Nat.mod_eq_of_lt j.isLt]
      have hv := he k (Or.inr (by simpa only [Nat.zero_add] using hk))
      change u (i+k)=v (i+k) at hv
      rwa [heq] at hv
  · intro he k hk
    have hk : r≤k.val := by rcases hk with hk | hk <;> omega
    change u (i+k)=v (i+k)
    apply he (i+k)
    by_cases hw : i.val+k.val < N
    · right
      rw [Fin.val_add,Nat.mod_eq_of_lt hw]
      omega
    · left
      rw [Fin.val_add,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

theorem rotate_first_range (r N : ℕ) (hN : 2≤N) (i : Fin N) (hi : i.val+r≤N)
    (u : Word σ N) :
    segmentWord 0 r (by omega) (rotateWord N hN i u)=segmentWord i.val r hi u := by
  funext j
  have hj := j.isLt
  change u (i+⟨0+j.val,by omega⟩)=u ⟨i.val+j.val,by omega⟩
  apply congrArg u
  apply Fin.ext
  change (i.val+(0+j.val))%N=i.val+j.val
  simpa only [Nat.zero_add] using Nat.mod_eq_of_lt (show i.val+j.val<N by omega)

theorem rotated_prefix_block {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (N : ℕ) (hN : 2≤N) (hr : r≤N) (i : Fin N) (hi : i.val+r≤N) :
    (blockWindow B N hr 0).submatrix (rotateWord N hN i) (rotateWord N hN i)=
      blockWindow B N hr ⟨i.val,by omega⟩ := by
  ext u v
  rw [Matrix.submatrix_apply,blockWindow_entry,blockWindow_entry]
  simp only [Fin.val_zero,Fin.val_mk,rotate_outside_range r N hN i hi,
    rotate_first_range r N hN i hi]

theorem rotateWord_composition (N : ℕ) (hN : 2≤N) (i j : Fin N) (w : Word σ N) :
    rotateWord N hN j (rotateWord N hN i w)=rotateWord N hN (i+j) w := by
  funext t
  change w (i+(j+t))=w ((i+j)+t)
  rw [add_assoc]

/-- Exact arbitrary-range internal window followed by a cyclic placement.
The external shift may wrap; the internal window never loses an endpoint. -/
theorem periodic_internal_window {r : ℕ} (B : Matrix (Word σ r) (Word σ r) ℂ)
    (k : ℕ) (j : Fin (k+1)) (N : ℕ) (hN : 2≤N) (hfit : r+k≤N) (i : Fin N)
    (hj : j.val<N) :
    periodicPlacement (MPSLocalParent.window B k j) N hN hfit i=
      periodicPlacement B N hN (by omega) (i+⟨j.val,hj⟩) := by
  have he : blockWindow (MPSLocalParent.window B k j) N hfit 0=
      blockWindow B N (by omega) ⟨j.val,by have:=j.isLt; omega⟩ := by
    simpa only [Fin.val_zero,Nat.add_zero] using block_window_nested B k j N hfit 0
  have hrot := rotated_prefix_block B N hN (by omega) ⟨j.val,hj⟩
    (by simp only [Fin.val_mk]; have:=j.isLt; omega)
  unfold periodicPlacement
  rw [he,← hrot]
  ext u v
  simp only [Matrix.submatrix_apply,rotateWord_composition]

#print axioms rotate_outside_range
#print axioms rotate_first_range
#print axioms rotated_prefix_block
#print axioms rotateWord_composition
#print axioms periodic_internal_window
end B22Continuation.MPSPeriodicBlockRotation
