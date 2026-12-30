
import MPSLocalEmbedding
import MPSKroneckerPositivity

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
namespace B22Continuation.MPSLocalParent
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.PSDTraceSupport
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem embedLeft_psd {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ}
    (hB : B.PosSemidef) : (embedLeft B).PosSemidef := by
  exact (B22Continuation.MPSKroneckerPositivity.left_identity σ hB).submatrix _

theorem embedRight_psd {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ}
    (hB : B.PosSemidef) : (embedRight B).PosSemidef := by
  exact (B22Continuation.MPSKroneckerPositivity.right_identity σ hB).submatrix _

def rightPad {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) :
    (k : ℕ) → Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ
  | 0 => h
  | k+1 => embedRight (rightPad h k)

/-- Every contiguous placement appears exactly once, with coefficient one.
The zero window is padded on the right; successor windows add one left identity. -/
def window {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) :
    (k : ℕ) → Fin (k+1) → Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ
  | 0,_ => h
  | k+1,i => Fin.cases (rightPad h (k+1)) (fun j => embedLeft (window h k j)) i

@[simp] theorem window_zero {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ) :
    window h k 0 = rightPad h k := by cases k <;> rfl
@[simp] theorem window_succ {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ)
    (k : ℕ) (j : Fin (k+1)) : window h (k+1) j.succ = embedLeft (window h k j) := rfl

theorem rightPad_psd {s : ℕ} {h : Matrix (Word σ s) (Word σ s) ℂ} (hh : h.PosSemidef) :
    ∀ k, (rightPad h k).PosSemidef := by
  intro k
  induction k with
  | zero => exact hh
  | succ k ih => exact embedRight_psd ih

theorem window_psd {s : ℕ} {h : Matrix (Word σ s) (Word σ s) ℂ} (hh : h.PosSemidef) :
    ∀ k i, (window h k i).PosSemidef := by
  intro k
  induction k with
  | zero => intro i; exact hh
  | succ k ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact rightPad_psd hh (k+1)
    · exact embedLeft_psd (ih j)

theorem embedRight_window {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ)
    (k : ℕ) (i : Fin (k+1)) : embedRight (window h k i) = window h (k+1) i.castSucc := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [window_zero,show (0 : Fin (k+2)).castSucc = 0 from rfl,window_zero]
      rfl
    · simp only [window_succ,Fin.castSucc_succ]
      rw [← embed_commute,ih j]

def openHamiltonian {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ) :
    Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ := ∑ i, window h k i

theorem openHamiltonian_psd {s : ℕ} {h : Matrix (Word σ s) (Word σ s) ℂ}
    (hh : h.PosSemidef) (k : ℕ) : (openHamiltonian h k).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun i hi => window_psd hh k i)

theorem openHamiltonian_succ {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ) :
    openHamiltonian h (k+1) = rightPad h (k+1) + embedLeft (openHamiltonian h k) := by
  unfold openHamiltonian
  rw [Fin.sum_univ_succ,embedLeft_sum]
  rfl

def canonicalParent {b : Type*} [Fintype b] [DecidableEq b]
    (A : σ → Matrix b b ℂ) (s k : ℕ) : Matrix (Word σ (s+k)) (Word σ (s+k)) ℂ :=
  openHamiltonian (excitedProjection A s) k

theorem canonicalParent_psd {b : Type*} [Fintype b] [DecidableEq b]
    (A : σ → Matrix b b ℂ) (s k : ℕ) : (canonicalParent A s k).PosSemidef :=
  openHamiltonian_psd (hermitian_idempotent_psd (excitedProjection_hermitian A s)
    (excitedProjection_idempotent A s)) k

#print axioms embedLeft_psd
#print axioms embedRight_psd
#print axioms embedRight_window
#print axioms openHamiltonian_succ
#print axioms canonicalParent_psd
end B22Continuation.MPSLocalParent
