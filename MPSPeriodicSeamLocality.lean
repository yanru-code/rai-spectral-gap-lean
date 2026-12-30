import MPSPeriodicOBCRestriction

noncomputable section
open Matrix
open scoped Kronecker
set_option maxHeartbeats 120000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicSeamLocality
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPaddingTransport B22Continuation.MPSTensorBlockPlacement
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def edgeShuffle (n : ℕ) : (σ×(Word σ n×σ))≃((σ×σ)×Word σ n) where
  toFun z := ((z.2.2,z.1),z.2.1)
  invFun z := (z.1.2,(z.2,z.1.1))
  left_inv z := by cases z with | mk a z => cases z; rfl
  right_inv z := by cases z with | mk z w => cases z; rfl

def edgeSplit (n : ℕ) : Word σ (n+2)≃((σ×σ)×Word σ n) :=
  (firstSplit (n+1)).trans
    (((Equiv.refl σ).prodCongr (lastSplit n)).trans (edgeShuffle n))

theorem edgeSplit_cons_snoc (n : ℕ) (a c : σ) (w : Word σ n) :
    edgeSplit n (Fin.cons a (Fin.snoc w c))=((c,a),w) := by
  simp [edgeSplit,edgeShuffle]

theorem wrap_rotation_word (n : ℕ) (a c : σ) (w : Word σ n) :
    rotateWord (n+2) (by omega) (Fin.last (n+1)) (Fin.cons a (Fin.snoc w c))=
      Fin.cons c (Fin.cons a w) := by
  funext j
  change (Fin.cons a (Fin.snoc w c) : Word σ (n+2)) (Fin.last (n+1)+j)=
    (Fin.cons c (Fin.cons a w) : Word σ (n+2)) j
  refine Fin.cases ?_ (fun k => ?_) j
  · have he : Fin.last (n+1)+(0 : Fin (n+2))=Fin.last (n+1) := add_zero _
    rw [he]
    simp
  · refine Fin.cases ?_ (fun l => ?_) k
    · have he : Fin.last (n+1)+(0 : Fin (n+1)).succ=0 := by
        apply Fin.ext
        change ((n+1)+1)%(n+2)=0
        simp [Nat.add_assoc]
      rw [he]
      simp
    · have he : Fin.last (n+1)+l.succ.succ=l.castSucc.succ := by
        apply Fin.ext
        rw [Fin.val_add]
        change ((n+1)+(l.val+1+1))%(n+2)=l.val+1
        have ht : (n+1)+(l.val+1+1)=(n+2)+(l.val+1) := by omega
        rw [ht,Nat.add_mod]
        simp [Nat.mod_eq_of_lt (show l.val+1<n+2 by have:=l.isLt; omega)]
      rw [he]
      simp

def edgeHamiltonian (h : Matrix (Word σ 2) (Word σ 2) ℂ) : Matrix (σ×σ) (σ×σ) ℂ :=
  fun x y => h (Fin.cons x.1 (fun _ : Fin 1 => x.2)) (Fin.cons y.1 (fun _ : Fin 1 => y.2))

/-- The wrap bond acts only on the two outside sites, in last/first order. -/
theorem wrap_bond_tensor (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) :
    periodicBond h (n+2) (by omega) (Fin.last (n+1))=
      (edgeHamiltonian h ⊗ₖ (1 : Matrix (Word σ n) (Word σ n) ℂ)).submatrix
        (edgeSplit n) (edgeSplit n) := by
  ext u v
  obtain ⟨⟨a,⟨w,c⟩⟩,hu⟩ := ((firstSplit (n+1)).trans ((Equiv.refl σ).prodCongr (lastSplit n))).symm.surjective u
  obtain ⟨⟨a',⟨w',c'⟩⟩,hv⟩ := ((firstSplit (n+1)).trans ((Equiv.refl σ).prodCongr (lastSplit n))).symm.surjective v
  subst u; subst v
  change periodicBond h (n+2) _ _ (Fin.cons a (Fin.snoc w c)) (Fin.cons a' (Fin.snoc w' c'))=
    (edgeHamiltonian h ⊗ₖ (1 : Matrix (Word σ n) (Word σ n) ℂ))
      (edgeSplit n (Fin.cons a (Fin.snoc w c))) (edgeSplit n (Fin.cons a' (Fin.snoc w' c')))
  simp only [periodicBond,Matrix.submatrix_apply,wrap_rotation_word]
  rw [castMat_entry,rightPad_entry]
  have he (z : Word σ n) (d e : σ) :
      segmentWord (N:=2+((n+2)-2)) 2 ((n+2)-2) (by omega)
        (fun j => (Fin.cons d (Fin.cons e z) : Word σ (n+2))
          (Fin.cast (show 2+((n+2)-2)=n+2 by omega) j))=z := by
    funext j
    have hj := j.isLt
    change j.val<n at hj
    change (Fin.cons d (Fin.cons e z) : Word σ (n+2)) ⟨2+j.val,by omega⟩=z ⟨j.val,hj⟩
    have hindex : (⟨2+j.val,by omega⟩ : Fin (n+2))=(⟨j.val,hj⟩ : Fin n).succ.succ := by
      apply Fin.ext
      simp only [Fin.val_mk,Fin.val_succ]
      omega
    rw [hindex]
    rfl
  have ht (z : Word σ n) (d e : σ) :
      takeWord (N:=2+((n+2)-2)) 2 (by omega)
        (fun j => (Fin.cons d (Fin.cons e z) : Word σ (n+2))
          (Fin.cast (show 2+((n+2)-2)=n+2 by omega) j))=Fin.cons d (fun _ : Fin 1 => e) := by
    funext j
    fin_cases j <;> rfl
  rw [edgeSplit_cons_snoc,edgeSplit_cons_snoc]
  simp only [he,ht,Matrix.kroneckerMap_apply,Matrix.one_apply]
  change (if w=w' then h _ _ else 0)=edgeHamiltonian h (c,a) (c',a')*(if w=w' then 1 else 0)
  split_ifs <;> simp [edgeHamiltonian,takeWord,Fin.cons]

theorem middle_tensor {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) :
    embedLeft (embedRight C)=
      ((1 : Matrix (σ×σ) (σ×σ) ℂ) ⊗ₖ C).submatrix (edgeSplit n) (edgeSplit n) := by
  ext u v
  obtain ⟨⟨a,⟨w,c⟩⟩,hu⟩ := ((firstSplit (n+1)).trans ((Equiv.refl σ).prodCongr (lastSplit n))).symm.surjective u
  obtain ⟨⟨a',⟨w',c'⟩⟩,hv⟩ := ((firstSplit (n+1)).trans ((Equiv.refl σ).prodCongr (lastSplit n))).symm.surjective v
  subst u; subst v
  change embedLeft (embedRight C) (Fin.cons a (Fin.snoc w c)) (Fin.cons a' (Fin.snoc w' c'))=
    ((1 : Matrix (σ×σ) (σ×σ) ℂ) ⊗ₖ C)
      (edgeSplit n (Fin.cons a (Fin.snoc w c))) (edgeSplit n (Fin.cons a' (Fin.snoc w' c')))
  rw [edgeSplit_cons_snoc,edgeSplit_cons_snoc]
  simp only [embedLeft_entry,Fin.cons_zero,Fin.tail_cons,embedRight_entry,Fin.snoc_last,
    Fin.init_snoc,Matrix.submatrix_apply,edgeSplit_cons_snoc,Matrix.kroneckerMap_apply,Matrix.one_apply]
  split_ifs <;> simp_all

/-- No seam energy may be silently discarded: this exact commutation is
the reason the seam vanishes on a genuine FF ground vector after a middle excitation. -/
theorem seam_commutes_middle (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (n : ℕ) (C : Matrix (Word σ n) (Word σ n) ℂ) :
    periodicBond h (n+2) (by omega) (Fin.last (n+1))*embedLeft (embedRight C)=
      embedLeft (embedRight C)*periodicBond h (n+2) (by omega) (Fin.last (n+1)) := by
  rw [wrap_bond_tensor,middle_tensor,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one,Matrix.one_mul]

#print axioms edgeSplit_cons_snoc
#print axioms wrap_rotation_word
#print axioms wrap_bond_tensor
#print axioms middle_tensor
#print axioms seam_commutes_middle
end B22Continuation.MPSPeriodicSeamLocality
