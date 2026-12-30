import MPSCanonicalWhitening
import MPSWeightedOrthogonality

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSWhiteningPullback
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSWeightedOrthogonality
variable {i j l : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [Fintype l] [DecidableEq l]

def leftInverse (U : Matrix i j ℂ) := (Uᴴ*U)⁻¹*Uᴴ

def pullback (U : Matrix i j ℂ) (sigma : Matrix i i ℂ) :=
  leftInverse U*sigma*(leftInverse U)ᴴ

theorem leftInverse_mul (U : Matrix i j ℂ) (hU : Function.Injective U.mulVec) :
    leftInverse U*U=1 := by
  have hu := full_column_gram_isUnit U hU
  dsimp [leftInverse]
  rw [Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)

/-- The support equation here is an explicit finite obligation, NOT a new
hypothesis of the manuscript theorem. The literal two-buffer support bridge is separate. -/
theorem pullback_reconstruct (U : Matrix i j ℂ) (sigma : Matrix i i ℂ)
    (hsigma : sigma.PosSemidef) (hsupport : (U*leftInverse U)*sigma=sigma) :
    (pullback U sigma).PosSemidef ∧ U*pullback U sigma*Uᴴ=sigma := by
  have hr : sigma*(U*leftInverse U)ᴴ=sigma := by
    have hh := congrArg Matrix.conjTranspose hsupport
    simpa only [Matrix.conjTranspose_mul,hsigma.isHermitian.eq] using hh
  refine ⟨hsigma.mul_mul_conjTranspose_same _,?_⟩
  calc
    _ = ((U*leftInverse U)*sigma)*(U*leftInverse U)ᴴ := by
      simp only [pullback,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    _ = sigma := by rw [hsupport,hr]

theorem pullback_metric_orthogonality (U : Matrix i j ℂ) (sigma : Matrix i i ℂ)
    (hU : Function.Injective U.mulVec) (hrec : U*pullback U sigma*Uᴴ=sigma)
    (K : Matrix j l ℂ) (hz : sigma*U*K=0) :
    pullback U sigma*(Uᴴ*U)*K=0 := by
  have hh := congrArg (fun Y => leftInverse U*Y) hz
  rw [← hrec] at hh
  simpa only [← Matrix.mul_assoc,leftInverse_mul U hU,Matrix.one_mul,Matrix.mul_zero] using hh

theorem pullback_trace (U : Matrix i j ℂ) (sigma : Matrix i i ℂ)
    (hrec : U*pullback U sigma*Uᴴ=sigma) :
    sigma.trace=(pullback U sigma*(Uᴴ*U)).trace := by
  calc
    _ = (U*pullback U sigma*Uᴴ).trace := congrArg Matrix.trace hrec.symm
    _ = _ := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm U (pullback U sigma*Uᴴ)

theorem pullback_trace_lower (U : Matrix i j ℂ) (sigma : Matrix i i ℂ)
    (hX : (pullback U sigma).PosSemidef) (hrec : U*pullback U sigma*Uᴴ=sigma)
    (eps w : ℝ) (heps : 0≤eps) (hupper : ((1+eps) • (1 : Matrix j j ℂ)-Uᴴ*U).PosSemidef)
    (hmass : 1-w≤sigma.trace.re) :
    (1-w)/(1+eps)≤(pullback U sigma).trace.re := by
  have hp := (Complex.nonneg_iff.mp (hX.trace_mul_nonneg hupper)).1
  have ht := congrArg Complex.re (pullback_trace U sigma hrec)
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  apply (div_le_iff₀ (by linarith : 0<1+eps)).mpr
  nlinarith

theorem pullback_overlap (U : Matrix i j ℂ) (sigma : Matrix i i ℂ)
    (hU : Function.Injective U.mulVec) (hsigma : sigma.PosSemidef)
    (hsupport : (U*leftInverse U)*sigma=sigma)
    (K : Matrix j l ℂ) (hK : Kᴴ*K=1) (hz : sigma*U*K=0)
    (eps : ℝ) (hnorm : ‖1-Uᴴ*U‖≤eps) :
    (pullback U sigma*(K*Kᴴ)).trace.re≤eps^2*(pullback U sigma).trace.re := by
  have hx := pullback_reconstruct U sigma hsigma hsupport
  exact overlap_bound _ _ K hx.1 (Matrix.isHermitian_conjTranspose_mul_self U) hK
    (pullback_metric_orthogonality U sigma hU hx.2 K hz) eps hnorm

#print axioms leftInverse_mul
#print axioms pullback_reconstruct
#print axioms pullback_metric_orthogonality
#print axioms pullback_trace
#print axioms pullback_trace_lower
#print axioms pullback_overlap
end B22Continuation.MPSWhiteningPullback
