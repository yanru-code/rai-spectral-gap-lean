import MPSZeroWitnessLocalFF
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSTensorBlockPlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def takeWord {N : ℕ} (n : ℕ) (hn : n ≤ N) (w : Word σ N) : Word σ n :=
  fun i => w ⟨i.val,by omega⟩
def segmentWord {N : ℕ} (start n : ℕ) (hn : start+n ≤ N) (w : Word σ N) : Word σ n :=
  fun i => w ⟨start+i.val,by omega⟩

theorem segmentWord_zero {N : ℕ} (w : Word σ N) : segmentWord 0 N (by omega) w=w := by
  funext i
  apply congrArg w
  apply Fin.ext
  simp [segmentWord]

theorem word_eq_init_last {n : ℕ} (u v : Word σ (n+1)) :
    u=v ↔ Fin.init u=Fin.init v ∧ u (Fin.last n)=v (Fin.last n) := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨hi,hl⟩
    calc
      u = Fin.snoc (Fin.init u) (u (Fin.last n)) := (Fin.snoc_init_self u).symm
      _ = Fin.snoc (Fin.init v) (v (Fin.last n)) := by rw [hi,hl]
      _ = v := Fin.snoc_init_self v

theorem word_eq_head_tail {n : ℕ} (u v : Word σ (n+1)) :
    u=v ↔ u 0=v 0 ∧ Fin.tail u=Fin.tail v := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨hh,ht⟩
    calc
      u = Fin.cons (u 0) (Fin.tail u) := (Fin.cons_self_tail u).symm
      _ = Fin.cons (v 0) (Fin.tail v) := by rw [hh,ht]
      _ = v := Fin.cons_self_tail v

theorem rightPad_entry {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p (u v : Word σ (n+p)), rightPad B p u v=
      if segmentWord n p (by omega) u=segmentWord n p (by omega) v
      then B (takeWord n (by omega) u) (takeWord n (by omega) v) else 0 := by
  intro p
  induction p with
  | zero =>
    intro u v
    have he : segmentWord n 0 (by omega) u=segmentWord n 0 (by omega) v := Subsingleton.elim _ _
    rw [if_pos he]
    rfl
  | succ p ih =>
    intro u v
    rw [rightPad,embedRight_entry,ih]
    have hp (w : Word σ (n+(p+1))) :
        takeWord (N:=n+p) n (by omega) (Fin.init w)=takeWord n (by omega) w := rfl
    have hs (w : Word σ (n+(p+1))) :
        Fin.init (segmentWord n (p+1) (by omega) w)=segmentWord (N:=n+p) n p (by omega) (Fin.init w) := rfl
    have hl (w : Word σ (n+(p+1))) :
        segmentWord n (p+1) (by omega) w (Fin.last p)=w (Fin.last (n+p)) := by
      apply congrArg w; apply Fin.ext; rfl
    simp only [hp,word_eq_init_last,hs,hl]
    split_ifs <;> simp_all

theorem leftPad_entry {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p (u v : Word σ (n+p)), leftPad B p u v=
      if takeWord p (by omega) u=takeWord p (by omega) v
      then B (segmentWord p n (by omega) u) (segmentWord p n (by omega) v) else 0 := by
  intro p
  induction p with
  | zero =>
    intro u v
    have he : takeWord 0 (by omega) u=takeWord 0 (by omega) v := Subsingleton.elim _ _
    rw [if_pos he]
    change B u v = _
    exact (congrArg₂ B (segmentWord_zero u) (segmentWord_zero v)).symm
  | succ p ih =>
    intro u v
    rw [leftPad,embedLeft_entry,ih]
    have hs (w : Word σ (n+(p+1))) :
        segmentWord (N:=n+p) p n (by omega) (Fin.tail w)=segmentWord (p+1) n (by omega) w := by
      funext i
      apply congrArg w; apply Fin.ext
      simp only [segmentWord,Fin.tail,Fin.val_succ]
      omega
    have ht (w : Word σ (n+(p+1))) :
        Fin.tail (takeWord (p+1) (by omega) w)=takeWord (N:=n+p) p (by omega) (Fin.tail w) := rfl
    have hh (w : Word σ (n+(p+1))) : takeWord (p+1) (by omega) w 0=w 0 := rfl
    simp only [hs,word_eq_head_tail,ht,hh]
    split_ifs <;> simp_all

theorem castMat_entry {a c : ℕ} (h : a=c) (B : Matrix (Word σ a) (Word σ a) ℂ)
    (u v : Word σ c) : castMat h B u v=B (fun i => u (Fin.cast h i)) (fun i => v (Fin.cast h i)) := by
  cases h
  rfl

#print axioms rightPad_entry
#print axioms leftPad_entry
#print axioms castMat_entry
end B22Continuation.MPSTensorBlockPlacement
