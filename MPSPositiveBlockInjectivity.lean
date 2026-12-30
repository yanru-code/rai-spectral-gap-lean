import MPSInjectivityEquivalence

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace B22Continuation.MPSPositiveBlockInjectivity
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSInjectivityEquivalence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem injective_succ_of_left_inverse (A : σ → Matrix b b ℂ)
    (R : σ → Matrix b b ℂ) (hR : (∑ x,R x*A x)=1)
    (n : ℕ) (hinj : Function.Injective (boundaryMap A n)) :
    Function.Injective (boundaryMap A (n+1)) := by
  intro B C hBC
  have hj : ∀ j,A j*B=A j*C := by
    intro j
    apply hinj
    apply PiLp.ext
    intro w
    have he := congrArg (fun v : EuclideanSpace ℂ (Word σ (n+1)) => v (Fin.snoc w j)) hBC
    change (B*wordProduct A (Fin.snoc w j)).trace=(C*wordProduct A (Fin.snoc w j)).trace at he
    rw [wordProduct_snoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.trace_mul_cycle B (wordProduct A w) (A j),
      Matrix.trace_mul_cycle C (wordProduct A w) (A j)] at he
    exact he
  calc
    B = (∑ j,R j*A j)*B := by rw [hR,Matrix.one_mul]
    _ = ∑ j,R j*(A j*B) := by simp only [Matrix.sum_mul,Matrix.mul_assoc]
    _ = ∑ j,R j*(A j*C) := by simp only [hj]
    _ = (∑ j,R j*A j)*C := by simp only [Matrix.sum_mul,Matrix.mul_assoc]
    _ = C := by rw [hR,Matrix.one_mul]

/-- One POSITIVE injective block already gives every longer block. No
unitality, stationary density, gauge, or spectral assumption is required. -/
theorem positive_block_eventual_injective (A : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap A k)) :
    ∀ m : ℕ,k≤m → Function.Injective (boundaryMap A m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨R,hR⟩ := exists_one_sided_inverse A j (wordSpan_of_boundary_injective A (j+1) hinj)
  intro m hm
  induction m,hm using Nat.le_induction with
  | base => exact hinj
  | succ m hm ih => exact injective_succ_of_left_inverse A R hR m ih

#print axioms injective_succ_of_left_inverse
#print axioms positive_block_eventual_injective
end B22Continuation.MPSPositiveBlockInjectivity
