import MPSPeriodicPhysicalOperator
import MPSTensorBlockPlacement

noncomputable section
open Matrix
set_option maxHeartbeats 90000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicWindowGeometry
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalParent
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPaddingTransport
open B22Continuation.MPSTensorBlockPlacement
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

abbrev OutsideEqual {N : ℕ} (s k : ℕ) (u v : Word σ N) : Prop :=
  ∀ j : Fin N, j.val<k ∨ k+s≤j.val → u j=v j

theorem suffix_eq_iff {s p : ℕ} (u v : Word σ (s+p)) :
    segmentWord s p (by omega) u=segmentWord s p (by omega) v ↔ OutsideEqual s 0 u v := by
  constructor
  · intro he j hj
    have hj' : s≤j.val := by rcases hj with hj | hj <;> omega
    have hv := congrFun he ⟨j.val-s,by omega⟩
    simpa [segmentWord,Nat.add_sub_of_le hj'] using hv
  · intro he
    funext j
    exact he ⟨s+j.val,by omega⟩ (Or.inr (by simp only [Fin.val_mk]; omega))

theorem outside_tail_iff {s p : ℕ} (k : ℕ) (u v : Word σ (s+p+1)) :
    OutsideEqual s (k+1) u v ↔ u 0=v 0 ∧ OutsideEqual s k (Fin.tail u) (Fin.tail v) := by
  constructor
  · intro he
    refine ⟨he 0 (Or.inl (by simp only [Fin.val_zero]; omega)),?_⟩
    intro j hj
    exact he j.succ (by simpa only [Fin.val_succ] using hj.imp (by omega) (by omega))
  · rintro ⟨h0,ht⟩ j hj
    induction j using Fin.cases with
    | zero => exact h0
    | succ l => exact ht l (by simp only [Fin.val_succ] at hj; omega)

theorem window_entry {s : ℕ} (B : Matrix (Word σ s) (Word σ s) ℂ) :
    ∀ p (i : Fin (p+1)) (u v : Word σ (s+p)), window B p i u v=
      if OutsideEqual s i.val u v then
        B (segmentWord (N:=s+p) i.val s (by omega) u)
          (segmentWord (N:=s+p) i.val s (by omega) v) else 0 := by
  intro p
  induction p with
  | zero =>
    intro i u v
    have hi : i=0 := by apply Fin.ext; have hi:=i.isLt; simp only [Fin.val_zero]; omega
    subst i
    have he : OutsideEqual s 0 u v := by intro j hj; rcases hj with hj | hj <;> omega
    simp only [if_pos he,window,segmentWord_zero,Fin.val_zero]
    congr 1 <;> (funext j; simp [segmentWord])
  | succ p ih =>
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro u v
      rw [window_zero,rightPad_entry]
      have he := suffix_eq_iff u v
      have ht (w : Word σ (s+(p+1))) :
          takeWord (N:=s+(p+1)) s (by omega) w=segmentWord (N:=s+(p+1)) 0 s (by omega) w := by
        funext j; simp [takeWord,segmentWord]
      simp only [he,ht,Fin.val_zero]
      rfl
    · intro u v
      have hk := k.isLt
      rw [window_succ,embedLeft_entry,ih]
      have hs (w : Word σ (s+(p+1))) :
          segmentWord (N:=s+p) k.val s (by omega) (Fin.tail w)=
            segmentWord (N:=s+(p+1)) (k.val+1) s (by omega) w := by
        funext j
        apply congrArg w
        apply Fin.ext
        simp only [segmentWord,Fin.tail,Fin.val_succ]
        omega
      rw [hs,hs]
      simp only [Fin.val_succ,outside_tail_iff]
      split_ifs <;> simp_all

theorem rotate_outside_iff (N : ℕ) (hN : 2≤N) (i : Fin N) (hi : i.val+2≤N)
    (u v : Word σ N) :
    OutsideEqual 2 0 (rotateWord N hN i u) (rotateWord N hN i v) ↔ OutsideEqual 2 i.val u v := by
  constructor
  · intro he j hj
    rcases hj with hj | hj
    · let k : Fin N := ⟨N+j.val-i.val,by omega⟩
      have hk : 2≤k.val := by dsimp [k]; omega
      have heq : i+k=j := by
        apply Fin.ext
        rw [Fin.val_add]
        have heq : i.val+k.val=N+j.val := by dsimp [k]; omega
        rw [heq,Nat.add_mod]
        simp [Nat.mod_eq_of_lt j.isLt]
      have hv := he k (Or.inr hk)
      change u (i+k)=v (i+k) at hv
      rwa [heq] at hv
    · let k : Fin N := ⟨j.val-i.val,by omega⟩
      have hk : 2≤k.val := by dsimp [k]; omega
      have heq : i+k=j := by
        apply Fin.ext
        rw [Fin.val_add]
        have heq : i.val+k.val=j.val := by dsimp [k]; omega
        rw [heq,Nat.mod_eq_of_lt j.isLt]
      have hv := he k (Or.inr hk)
      change u (i+k)=v (i+k) at hv
      rwa [heq] at hv
  · intro he k hk
    have hk : 2≤k.val := by rcases hk with hk | hk <;> omega
    change u (i+k)=v (i+k)
    apply he (i+k)
    by_cases hw : i.val+k.val<N
    · right
      rw [Fin.val_add,Nat.mod_eq_of_lt hw]
      omega
    · left
      rw [Fin.val_add,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega

theorem rotated_first_segment (N : ℕ) (hN : 2≤N) (i : Fin N) (hi : i.val+2≤N)
    (u : Word σ N) :
    segmentWord 0 2 (by omega) (rotateWord N hN i u)=segmentWord i.val 2 hi u := by
  funext j
  have hj := j.isLt
  change u (i+⟨0+j.val,by omega⟩)=u ⟨i.val+j.val,by omega⟩
  apply congrArg u
  apply Fin.ext
  change (i.val+(0+j.val))%N=i.val+j.val
  simpa only [Nat.zero_add] using (Nat.mod_eq_of_lt (show i.val+j.val<N by omega))

#print axioms suffix_eq_iff
#print axioms outside_tail_iff
#print axioms window_entry
#print axioms rotate_outside_iff
#print axioms rotated_first_segment
end B22Continuation.MPSPeriodicWindowGeometry
