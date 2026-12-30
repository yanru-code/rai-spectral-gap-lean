import MPSActualGNSRepresentation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace B22Continuation.MPSGroundNullExpectation
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSActualGNSRepresentation B22Continuation.MPSLocalAlgebraicLimit
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem null_square_right_product (q : QuantumState σ) (z : QuasiLocal σ)
    (hz : q.functional (star z*z)=0) (x : QuasiLocal σ) :
    q.functional (x*(star z*z))=0 := by
  have hv : stateVector q z=0 := by
    apply norm_eq_zero.mp
    have hn := stateVector_norm_sq q z
    rw [hz,Complex.zero_re] at hn
    nlinarith [norm_nonneg (stateVector q z)]
  have he := stateVector_inner q (z*star x) z
  rw [hv,inner_zero_right] at he
  simpa only [star_mul,star_star,mul_assoc] using he.symm

theorem null_positive_local_right_product (q : QuantumState σ) (n : ℕ)
    (H : LocalMat σ n) (hH : H.PosSemidef)
    (hz : q.functional (localToGlobal n H)=0) (x : QuasiLocal σ) :
    q.functional (x*localToGlobal n H)=0 := by
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  have he : localToGlobal n H=star (localToGlobal n Z)*localToGlobal n Z := by
    rw [hZ,map_mul,map_star]
  rw [he] at hz ⊢
  exact null_square_right_product q _ hz x

set_option pp.fullNames true in
#print axioms null_square_right_product
set_option pp.fullNames true in
#print axioms null_positive_local_right_product
end B22Continuation.MPSGroundNullExpectation
