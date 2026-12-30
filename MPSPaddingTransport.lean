import MPSDefectTransport

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 300000
set_option autoImplicit false
namespace B22Continuation.MPSPaddingTransport
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def castMat {a b : ℕ} (h : a=b) (B : Matrix (Word σ a) (Word σ a) ℂ) :
    Matrix (Word σ b) (Word σ b) ℂ := cast (congrArg (fun n => Matrix (Word σ n) (Word σ n) ℂ) h) B

theorem castMat_sum {a b : ℕ} (h : a=b) {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ a) (Word σ a) ℂ) : castMat h (∑ i, B i)=∑ i, castMat h (B i) := by cases h; rfl
theorem castMat_sub {a b : ℕ} (h : a=b) (B C : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat h (B-C)=castMat h B-castMat h C := by cases h; rfl
theorem castMat_smul {a b : ℕ} (h : a=b) (c : ℝ) (B : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat h (c • B)=c • castMat h B := by cases h; rfl
theorem castMat_psd {a b : ℕ} (h : a=b) {B : Matrix (Word σ a) (Word σ a) ℂ}
    (hB : B.PosSemidef) : (castMat h B).PosSemidef := by cases h; exact hB
theorem castMat_embedRight {a b : ℕ} (h : a=b) (B : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat (congrArg Nat.succ h) (embedRight B)=embedRight (castMat h B) := by cases h; rfl

theorem embedRight_sub {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    embedRight (B-C)=embedRight B-embedRight C := by
  ext u v
  simp only [embedRight,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,sub_mul]

theorem embedRight_smul {n : ℕ} (c : ℝ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    embedRight (c • B)=c • embedRight B := by
  ext u v
  simp only [embedRight,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_mul_assoc]

theorem rightPad_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, rightPad (∑ i, B i) p=∑ i, rightPad (B i) p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [rightPad,ih,embedRight_sum]; rfl

theorem rightPad_sub {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, rightPad (B-C) p=rightPad B p-rightPad C p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [rightPad,ih,embedRight_sub]; rfl

theorem rightPad_smul {n : ℕ} (c : ℝ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, rightPad (c • B) p=c • rightPad B p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [rightPad,ih,embedRight_smul]; rfl

/-- Exact transport into the same ambient word space; only the first k+1
windows occur, once each. No duplicated or weighted parent is substituted. -/
theorem rightPad_window {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ) (i : Fin (k+1)) :
    ∀ p, castMat (Nat.add_assoc s k p) (rightPad (window h k i) p)=
      window h (k+p) (i.castLE (by omega)) := by
  intro p
  induction p with
  | zero =>
    change window h k i=window h k _
    rfl
  | succ p ih =>
    change castMat (congrArg Nat.succ (Nat.add_assoc s k p))
      (embedRight (rightPad (window h k i) p))=window h (k+(p+1)) _
    rw [castMat_embedRight (Nat.add_assoc s k p),ih,embedRight_window]
    congr 1

theorem rightPad_openHamiltonian {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k p : ℕ) :
    castMat (Nat.add_assoc s k p) (rightPad (openHamiltonian h k) p)=
      ∑ i : Fin (k+1), window h (k+p) (i.castLE (by omega)) := by
  rw [openHamiltonian,rightPad_sum,castMat_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact rightPad_window h k i p

#print axioms castMat_psd
#print axioms rightPad_sub
#print axioms rightPad_smul
#print axioms rightPad_window
#print axioms rightPad_openHamiltonian
end B22Continuation.MPSPaddingTransport
