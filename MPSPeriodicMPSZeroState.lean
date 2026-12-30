import MPSPeriodicPhysicalOperator
import MPSPhysicalBufferAnnihilation
import MPSWordSpan
import Mathlib.Data.List.Rotate

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPhysicalBufferAnnihilation B22Continuation.MPSGroundProjection
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCanonicalState
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def periodicMPS (A : σ → Matrix b b ℂ) (N : ℕ) := boundaryMap A N 1

theorem periodicMPS_nonzero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (ht : rho.trace=1) (N : ℕ) (hs : wordSpan A N=⊤) : periodicMPS A N≠0 := by
  intro hz
  have hi : (1 : Matrix b b ℂ)=0 := boundaryMap_injective_of_wordSpan A N hs (by
    simpa only [periodicMPS,map_zero] using hz)
  have hr : rho=0 := by simpa only [Matrix.mul_one,Matrix.mul_zero] using congrArg (rho * ·) hi
  have hc : (0 : ℂ)=1 := by simpa only [hr,Matrix.trace_zero] using ht
  exact zero_ne_one hc

theorem trace_list_rotation (l : List (Matrix b b ℂ)) (i : ℕ) (hi : i≤l.length) :
    ((l.rotate i).prod).trace=l.prod.trace := by
  rw [List.rotate_eq_drop_append_take hi,List.prod_append,Matrix.trace_mul_comm,
    ← List.prod_append,List.take_append_drop]

theorem rotated_word_list (A : σ → Matrix b b ℂ) (N : ℕ) (hN : 2≤N)
    (i : Fin N) (w : Word σ N) :
    List.ofFn (fun j => A (rotateWord N hN i w j))=
      (List.ofFn (fun j => A (w j))).rotate i.val := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_ofFn,List.getElem_rotate,List.length_ofFn]
    apply congrArg A
    change w (i+⟨j,by simpa using hj⟩)=w _
    apply congrArg w
    apply Fin.ext
    simp [rotateWord,Fin.val_add,Nat.add_comm]

theorem periodicMPS_rotation (A : σ → Matrix b b ℂ) (N : ℕ) (hN : 2≤N)
    (i : Fin N) (w : Word σ N) :
    periodicMPS A N (rotateWord N hN i w)=periodicMPS A N w := by
  change (1*wordProduct A (rotateWord N hN i w)).trace=(1*wordProduct A w).trace
  simp only [Matrix.one_mul,wordProduct,rotated_word_list]
  exact trace_list_rotation _ _ (by simpa using i.isLt.le)


#print axioms periodicMPS_nonzero
#print axioms trace_list_rotation
#print axioms rotated_word_list
#print axioms periodicMPS_rotation
end B22Continuation.MPSPeriodicMPSZeroState
