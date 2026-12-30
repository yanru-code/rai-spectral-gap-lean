import MPSLocalStateFunctionals
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 600000
set_option autoImplicit false
namespace B22Continuation.MPSLocalStateOperatorBound
open B22Continuation.MPSLocalStateFunctionals B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSCenteredDensityCompactness
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The norm on B is the C*-compatible L2 OPERATOR norm, not a Frobenius norm.
Singular PSD densities are allowed; trace one is the only normalization. -/
theorem density_trace_operator_bound (C B : Matrix ι ι ℂ) (hC : C.PosSemidef) (ht : C.trace=1) :
    ‖(C*B).trace‖ ≤ ‖B‖ := by
  haveI : Nonempty ι := by
    by_contra he
    letI : IsEmpty ι := not_nonempty_iff.mp he
    have h0 : C.trace=0 := by simp [Matrix.trace]
    exact zero_ne_one (h0.symm.trans ht)
  let b : ℝ := ‖B‖
  change ‖(C*B).trace‖ ≤ b
  have hb : 0 ≤ b := norm_nonneg B
  have hBB : (b^2 • (1 : Matrix ι ι ℂ)-Bᴴ*B).PosSemidef := by
    have hp := Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq B)
    simpa only [Matrix.star_eq_conjTranspose,Algebra.algebraMap_eq_smul_one] using hp
  have htbound : (B*C*Bᴴ).trace.re ≤ b^2 := by
    have hp := (Complex.nonneg_iff.mp (hC.trace_mul_nonneg hBB)).1
    have htrace : (B*C*Bᴴ).trace=(C*(Bᴴ*B)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm B (C*Bᴴ)
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      Matrix.mul_one,ht,Complex.sub_re,Complex.real_smul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,
      mul_zero,mul_one,sub_zero] at hp
    rw [htrace]
    linarith
  -- The following LOCAL seminorm is used only for weighted Cauchy-Schwarz.
  -- b above retains the original L2 operator norm, independently of this instance.
  let sn := C.toMatrixSeminormedAddCommGroup ι hC
  letI : SeminormedAddCommGroup (Matrix ι ι ℂ) := sn
  letI : Norm (Matrix ι ι ℂ) := sn.toNorm
  letI : InnerProductSpace ℂ (Matrix ι ι ℂ) := C.toMatrixInnerProductSpace ι hC
  have hsq (Z : Matrix ι ι ℂ) : ‖Z‖^2=(Z*C*Zᴴ).trace.re := norm_sq_eq_re_inner (𝕜:=ℂ) Z
  have hsI := hsq (1 : Matrix ι ι ℂ)
  simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,ht,Complex.one_re] at hsI
  have hI : ‖(1 : Matrix ι ι ℂ)‖=1 := by nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]
  have hZ := hsq B
  have hB : ‖B‖ ≤ b := by nlinarith [norm_nonneg B]
  have hi := norm_inner_le_norm (𝕜:=ℂ) (1 : Matrix ι ι ℂ) B
  change ‖(B*C*(1 : Matrix ι ι ℂ)ᴴ).trace‖ ≤ ‖(1 : Matrix ι ι ℂ)‖*‖B‖ at hi
  rw [Matrix.conjTranspose_one,Matrix.mul_one,Matrix.trace_mul_comm,hI,one_mul] at hi
  exact hi.trans hB

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem local_evaluation_operator_bound (F : DensityFamily (σ:=σ)) (n : ℕ)
    (B : Matrix (B22Continuation.MPSWordNesting.Word σ (n+n+1))
      (B22Continuation.MPSWordNesting.Word σ (n+n+1)) ℂ) :
    ‖localEvaluation F n B‖ ≤ ‖B‖ :=
  density_trace_operator_bound (matrix (F n)) B (matrix_properties (F n)).1 (matrix_properties (F n)).2

#print axioms density_trace_operator_bound
#print axioms local_evaluation_operator_bound
end B22Continuation.MPSLocalStateOperatorBound
