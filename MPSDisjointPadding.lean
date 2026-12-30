import MPSTensorBlockPlacement

noncomputable section
open Matrix
open scoped ComplexOrder Kronecker
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSDisjointPadding
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSTensorBlockPlacement
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def blockLeft {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (p : ℕ) :
    Matrix (Word σ (n+p)) (Word σ (n+p)) ℂ :=
  (B ⊗ₖ (1 : Matrix (Word σ p) (Word σ p) ℂ)).submatrix
    (Fin.appendEquiv n p).symm (Fin.appendEquiv n p).symm

def blockRight (n : ℕ) {p : ℕ} (D : Matrix (Word σ p) (Word σ p) ℂ) :
    Matrix (Word σ (n+p)) (Word σ (n+p)) ℂ :=
  ((1 : Matrix (Word σ n) (Word σ n) ℂ) ⊗ₖ D).submatrix
    (Fin.appendEquiv n p).symm (Fin.appendEquiv n p).symm

theorem rightPad_block {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (p : ℕ) :
    rightPad B p=blockLeft B p := by
  ext u v
  rw [rightPad_entry]
  simp only [blockLeft,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
  change (if segmentWord n p (by omega) u=segmentWord n p (by omega) v then B (takeWord n (by omega) u) (takeWord n (by omega) v) else 0)=
    B (takeWord n (by omega) u) (takeWord n (by omega) v)*(if segmentWord n p (by omega) u=segmentWord n p (by omega) v then 1 else 0)
  split_ifs <;> simp

theorem leftPad_block {n p : ℕ} (D : Matrix (Word σ p) (Word σ p) ℂ) :
    castMat (Nat.add_comm p n) (leftPad D n)=blockRight n D := by
  ext u v
  rw [castMat_entry,leftPad_entry]
  simp only [blockRight,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
  change (if takeWord n (by omega) u=takeWord n (by omega) v then D (segmentWord n p (by omega) u) (segmentWord n p (by omega) v) else 0)=
    (if takeWord n (by omega) u=takeWord n (by omega) v then 1 else 0)*D (segmentWord n p (by omega) u) (segmentWord n p (by omega) v)
  split_ifs <;> simp

theorem blockLeft_right_commute {n p : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (D : Matrix (Word σ p) (Word σ p) ℂ) :
    blockLeft B p*blockRight n D=blockRight n D*blockLeft B p := by
  unfold blockLeft blockRight
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_one,Matrix.one_mul]

theorem rightPad_leftPad_commute {n p : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (D : Matrix (Word σ p) (Word σ p) ℂ) :
    rightPad B p*castMat (Nat.add_comm p n) (leftPad D n)=
      castMat (Nat.add_comm p n) (leftPad D n)*rightPad B p := by
  rw [rightPad_block,leftPad_block]
  exact blockLeft_right_commute B D

theorem castMat_trans {a c d : ℕ} (h : a=c) (k : c=d) (B : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat k (castMat h B)=castMat (h.trans k) B := by cases h; cases k; rfl

theorem leftPad_cast_count {n p q : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (h : p=q) :
    castMat (congrArg (fun k => n+k) h) (leftPad B p)=leftPad B q := by cases h; rfl

theorem leftPad_add {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) (p : ℕ) :
    ∀ q, castMat (Nat.add_assoc n p q) (leftPad (leftPad B p) q)=leftPad B (p+q) := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih =>
    change castMat (congrArg Nat.succ (Nat.add_assoc n p q))
      (embedLeft (leftPad (leftPad B p) q))=leftPad B (p+(q+1))
    rw [castMat_embedLeft (Nat.add_assoc n p q),ih]
    rfl

/-- Actual equal-width end blocks commute whenever the intervening identity
padding is at least the local block length. No positivity is needed. -/
theorem disjoint_end_padding_commute {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ)
    (d : ℕ) (hd : n ≤ d) : rightPad B d*leftPad C d=leftPad C d*rightPad B d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have he : castMat (Nat.add_comm (n+k) n) (leftPad (leftPad C k) n)=leftPad C (n+k) := by
    calc
      _ = castMat (congrArg (fun v => n+v) (Nat.add_comm k n))
          (castMat (Nat.add_assoc n k n) (leftPad (leftPad C k) n)) := by rw [castMat_trans]
      _ = _ := by
        rw [leftPad_add]
        exact leftPad_cast_count C (Nat.add_comm k n)
  have h := rightPad_leftPad_commute B (leftPad C k)
  rwa [he] at h

#print axioms rightPad_block
#print axioms leftPad_block
#print axioms blockLeft_right_commute
#print axioms rightPad_leftPad_commute
#print axioms leftPad_add
#print axioms disjoint_end_padding_commute
end B22Continuation.MPSDisjointPadding
