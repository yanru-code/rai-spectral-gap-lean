import MPSPositiveBlockInjectivity
import MPSStationaryExists

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSPerronNonvanishing
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalKernel B22Continuation.MPSInjectivityEquivalence
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem kraus_gram_posDef (A : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap A k)) :
    (∑ i,(A i)ᴴ*A i).PosDef := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨R,hR⟩ := exists_one_sided_inverse A j (wordSpan_of_boundary_injective A (j+1) hinj)
  have hp : (∑ i,(A i)ᴴ*A i).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun i _ => Matrix.posSemidef_conjTranspose_mul_self (A i))
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hp.isHermitian
  intro x hx
  have hn : star x ⬝ᵥ ((∑ i,(A i)ᴴ*A i)*ᵥx)≠0 := by
    intro hz
    have hxs := (psd_sum_kernel_iff (fun i => (A i)ᴴ*A i)
      (fun i => Matrix.posSemidef_conjTranspose_mul_self (A i)) x).mp
        (hp.dotProduct_mulVec_zero_iff.mp hz)
    have ha : ∀ i,A i*ᵥx=0 := fun i =>
      (Matrix.conjTranspose_mul_self_mulVec_eq_zero (A i) x).mp (hxs i)
    apply hx
    calc
      x = (∑ i,R i*A i)*ᵥx := by rw [hR,Matrix.one_mulVec]
      _ = 0 := by simp only [Matrix.sum_mulVec,← Matrix.mulVec_mulVec,ha,Matrix.mulVec_zero,Finset.sum_const_zero]
  exact lt_of_le_of_ne (hp.dotProduct_mulVec_nonneg x) hn.symm

theorem forward_trace_positive (A : σ → Matrix b b ℂ)
    (k : ℕ) (hk : 0<k) (hinj : Function.Injective (boundaryMap A k))
    (X : Matrix b b ℂ) (hX : X.PosSemidef) (hne : X≠0) :
    0 < (∑ i,A i*X*(A i)ᴴ).trace.re := by
  have he : (∑ i,A i*X*(A i)ᴴ).trace=((∑ i,(A i)ᴴ*A i)*X).trace := by
    simp only [Matrix.trace_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    exact Matrix.trace_mul_cycle (A i) X (A i)ᴴ
  rw [he]
  exact (RCLike.pos_iff.mp ((kraus_gram_posDef A k hk hinj).trace_mul_pos_of_posSemidef_of_ne_zero hX hne)).1

set_option pp.fullNames true in
#print axioms kraus_gram_posDef
set_option pp.fullNames true in
#print axioms forward_trace_positive
end B22Continuation.MPSPerronNonvanishing
