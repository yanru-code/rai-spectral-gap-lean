
import MPSGroundProjection

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
namespace B22Continuation.MPSLocalParent
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.PSDTraceSupport
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem embedLeft_entry {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (u v : Word σ (n+1)) :
    embedLeft B u v = if u 0 = v 0 then B (Fin.tail u) (Fin.tail v) else 0 := by
  simp [embedLeft,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,firstSplit]

theorem embedRight_entry {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ)
    (u v : Word σ (n+1)) :
    embedRight B u v = if u (Fin.last n) = v (Fin.last n) then B (Fin.init u) (Fin.init v) else 0 := by
  simp [embedRight,Matrix.submatrix_apply,Matrix.kronecker_apply,Matrix.one_apply,lastSplit]

theorem embed_commute {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    embedLeft (embedRight B) = embedRight (embedLeft B) := by
  ext u v
  simp only [embedLeft_entry,embedRight_entry]
  simp only [Fin.tail,Fin.init,Fin.castSucc_zero,Fin.succ_last,Fin.castSucc_succ]
  split_ifs <;> simp_all [Fin.tail_init_eq_init_tail]

theorem embedLeft_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ n) (Word σ n) ℂ) : embedLeft (∑ i, B i) = ∑ i, embedLeft (B i) := by
  ext u v
  by_cases h : u 0 = v 0 <;> simp [embedLeft_entry,h]

theorem embedRight_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ n) (Word σ n) ℂ) : embedRight (∑ i, B i) = ∑ i, embedRight (B i) := by
  ext u v
  by_cases h : u (Fin.last n) = v (Fin.last n) <;> simp [embedRight_entry,h]


#print axioms embed_commute
#print axioms embedLeft_sum
#print axioms embedRight_sum
end B22Continuation.MPSLocalParent
