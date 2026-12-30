
import MPSFixedPointFaithfulness
import MPSBetaStrongDual

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 400000
namespace B22Continuation.MPSCanonicalState
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalDensity
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSInjectivityEquivalence
open B22Continuation.MPSWordSpan B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Literal finite density of a canonical transfer-matrix MPS. -/
def localDensity (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    Matrix (Word σ n) (Word σ n) ℂ :=
  fun w v => (rho * wordProduct A w * (wordProduct A v)ᴴ).trace

theorem localDensity_eq_gram (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ) :
    localDensity A n rho = density A n (virtualWeight rho) := by
  ext w v
  exact (density_entry A n rho w v).symm

theorem localDensity_psd (A : σ → Matrix b b ℂ) (n : ℕ)
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) : (localDensity A n rho).PosSemidef := by
  rw [localDensity_eq_gram]
  exact density_psd A n (B22Continuation.MPSKroneckerPositivity.left_identity b hrho.transpose)

theorem left_marginal (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (hstationary : dualTransfer A rho=rho) (w v : Word σ n) :
    (∑ a, localDensity A (n+1) rho (Fin.cons a w) (Fin.cons a v)) = localDensity A n rho w v := by
  have ha : ∀ a, localDensity A (n+1) rho (Fin.cons a w) (Fin.cons a v) =
      ((A a)ᴴ * rho * A a * wordProduct A w * (wordProduct A v)ᴴ).trace := by
    intro a
    unfold localDensity
    rw [wordProduct_cons,wordProduct_cons,Matrix.conjTranspose_mul]
    calc
      _ = ((rho * A a) * (wordProduct A w * (wordProduct A v)ᴴ) * (A a)ᴴ).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((A a)ᴴ * (rho * A a) * (wordProduct A w * (wordProduct A v)ᴴ)).trace := Matrix.trace_mul_cycle _ _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  simp only [ha]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.sum_mul]
  rw [show (∑ a, (A a)ᴴ * rho * A a)=rho from hstationary]
  rfl

theorem right_marginal (A : σ → Matrix b b ℂ) (n : ℕ) (rho : Matrix b b ℂ)
    (hunital : (∑ a, A a * (A a)ᴴ)=1) (w v : Word σ n) :
    (∑ a, localDensity A (n+1) rho (Fin.snoc w a) (Fin.snoc v a)) = localDensity A n rho w v := by
  unfold localDensity
  simp only [wordProduct_snoc,Matrix.conjTranspose_mul]
  rw [← Matrix.trace_sum]
  have he : (∑ a, rho * (wordProduct A w * A a) * ((A a)ᴴ * (wordProduct A v)ᴴ)) =
      rho * wordProduct A w * (∑ a, A a * (A a)ᴴ) * (wordProduct A v)ᴴ := by
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rw [he,hunital,Matrix.mul_one]

theorem localDensity_trace_one (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (htrace : rho.trace=1) (hstationary : dualTransfer A rho=rho) :
    ∀ n, (localDensity A n rho).trace=1 := by
  intro n
  induction n with
  | zero => simpa [Matrix.trace,Matrix.diag,localDensity,wordProduct,Word,List.ofFn_zero] using htrace
  | succ n ih =>
    change (∑ w : Word σ (n+1), localDensity A (n+1) rho w w)=1
    let e := Fin.consEquiv (fun _ : Fin (n+1) => σ)
    rw [← e.sum_comp (fun w => localDensity A (n+1) rho w w),Fintype.sum_prod_type,Finset.sum_comm]
    change (∑ w : Word σ n, ∑ a, localDensity A (n+1) rho (Fin.cons a w) (Fin.cons a w))=1
    simp only [left_marginal A n rho hstationary]
    exact ih

/-- Beta dichotomy with a PSD trace-one stationary virtual state and literal
MPS expectation. Strict positivity and all finite-SDP hypotheses are derived.
Abstract primitive-state canonicalization is NOT asserted by this theorem. -/
theorem canonical_beta (A : σ → Matrix b b ℂ) (s n : ℕ) (hs : 2 ≤ s)
    (hinj : ∀ m, s-1 ≤ m → Function.Injective (boundaryMap A m))
    (hR : s ≤ n+1) (hd : 2 ≤ Fintype.card σ)
    (hn : Fintype.card b * Fintype.card b ≤ n)
    (rho : Matrix b b ℂ) (hrho : rho.PosSemidef) (htrace : rho.trace=1)
    (hstationary : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h * localDensity A 2 rho).trace=0) :
    let G := actualG A s n hR
    let H := actualH h hh n (hs.trans hR)
    (RawPositive A n G H ∨ RawZero A n G H) ∧ ¬ (RawPositive A n G H ∧ RawZero A n G H) := by
  have hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤ :=
    fun m hm => wordSpan_of_boundary_injective A m (hinj m hm)
  have hrpd := stationary_posDef A (s-1) (hspan (s-1) le_rfl) rho hrho htrace hstationary
  apply actual_beta_dichotomy A s n hs hspan hR (eventually_dimension_inequality hd n hn)
    (virtualWeight rho) (virtualWeight_posDef rho hrpd) h hh
  rwa [← localDensity_eq_gram]

#print axioms localDensity_eq_gram
#print axioms localDensity_psd
#print axioms left_marginal
#print axioms right_marginal
#print axioms localDensity_trace_one
#print axioms canonical_beta
end B22Continuation.MPSCanonicalState
