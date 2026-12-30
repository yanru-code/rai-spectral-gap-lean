import MPSPositiveEigenvector
import MPSPerronNonvanishing
import MPSForwardEigenFaithfulness

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace B22Continuation.MPSForwardPerronExists
open SemidefiniteProgram B22Continuation.QFaceIsometry
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSStationaryExists B22Continuation.MPSPositiveEigenvector
open B22Continuation.MPSPerronNonvanishing B22Continuation.MPSForwardEigenFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b] [Nonempty b]

/-- Positive definite forward transfer eigenvector, constructed from one
positive injective block. No unitality or stationary density is supplied. -/
theorem forward_perron_exists (A : σ → Matrix b b ℂ) (k : ℕ) (hk : 0<k)
    (hinj : Function.Injective (boundaryMap A k)) :
    ∃ (R : Matrix b b ℂ) (r : ℝ),R.PosDef ∧ R.trace=1 ∧ 0<r ∧
      (∑ i,A i*R*(A i)ᴴ)=r • R := by
  let T := dualH (fun i => (A i)ᴴ)
  have hmat : ∀ X,HermitianMatrix.toMatrix _ (T X)=
      ∑ i,A i*HermitianMatrix.toMatrix _ X*(A i)ᴴ := by
    intro X
    simp only [T,dualH_matrix,dualTransfer,Matrix.conjTranspose_conjTranspose]
  have hp : ∀ X,X ∈ HermitianMatrix.psdCone b → T X ∈ HermitianMatrix.psdCone b := by
    intro X hX
    change (HermitianMatrix.toMatrix _ (T X)).PosSemidef
    rw [hmat]
    exact Matrix.posSemidef_sum Finset.univ (fun i _ => hX.mul_mul_conjTranspose_same (A i))
  have htrace : ∀ X ∈ densitySet (b:=b),0<traceH (T X) := by
    intro X hX
    rw [traceH_eq,hmat]
    apply forward_trace_positive A k hk hinj _ hX.1
    intro hz
    have he := hX.2
    rw [traceH_eq,hz,Matrix.trace_zero,Complex.zero_re] at he
    exact zero_ne_one he
  obtain ⟨X,hX,r,hr,he⟩ := positive_density_eigenvector T hp htrace
  let R := HermitianMatrix.toMatrix _ X
  have ht : R.trace=1 := by
    have him : R.trace.im=0 := (RCLike.nonneg_iff.mp (show R.PosSemidef from hX.1).trace_nonneg).2
    apply Complex.ext
    · simpa only [R,← traceH_eq,Complex.one_re] using hX.2
    · exact him
  have he' : (∑ i,A i*R*(A i)ᴴ)=r • R := by
    have h := congrArg (HermitianMatrix.toMatrix b) he
    rw [hmat,HermitianMatrix.toMatrix_smul] at h
    calc
      _ = (r : ℂ) • R := h
      _ = r • R := by ext i j;rfl
  exact ⟨R,r,forward_eigen_posDef A k (wordSpan_of_boundary_injective A k hinj) R hX.1 ht r he',ht,hr,he'⟩

set_option pp.fullNames true in
#print axioms forward_perron_exists
end B22Continuation.MPSForwardPerronExists
