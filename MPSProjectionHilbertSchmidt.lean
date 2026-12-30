import MPSGeneralBufferEffectiveMoments

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder InnerProductSpace
set_option maxHeartbeats 160000
set_option autoImplicit false
namespace B22Continuation.MPSProjectionHilbertSchmidt
open B22Continuation.MPSPurificationNorms B22Continuation.PSDTraceSupport
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def energy (H : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) : ℝ := (U*Uᴴ*H).trace.re

theorem vectorize_add (U V : Matrix ι κ ℂ) : vectorize (U+V)=vectorize U+vectorize V := rfl
theorem vectorize_sub (U V : Matrix ι κ ℂ) : vectorize (U-V)=vectorize U-vectorize V := rfl

theorem inner_trace (U V : Matrix ι κ ℂ) :
    ⟪vectorize U,vectorize V⟫_ℂ=(V*Uᴴ).trace := by
  simp [vectorize,PiLp.inner_apply,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Fintype.sum_prod_type,mul_comm]

theorem inner_energy (H : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) :
    (⟪vectorize U,vectorize (H*U)⟫_ℂ).re=energy H U := by
  rw [inner_trace]
  exact congrArg Complex.re (by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm H (U*Uᴴ))

theorem norm_action_sq (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) :
    ‖vectorize (A*U)‖^2=energy (Aᴴ*A) U := by
  rw [vectorize_norm_sq,Matrix.conjTranspose_mul]
  exact congrArg Complex.re (by simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm A (U*Uᴴ*Aᴴ))

theorem hermitian_cross_real (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (U V : Matrix ι κ ℂ) :
    (⟪vectorize V,vectorize (H*U)⟫_ℂ).re=(⟪vectorize U,vectorize (H*V)⟫_ℂ).re := by
  rw [inner_trace,inner_trace]
  have he : star (H*U*Vᴴ).trace=(H*V*Uᴴ).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,hH.eq]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (V*Uᴴ) H
  have hr := congrArg Complex.re he
  simpa only [Complex.star_def,Complex.conj_re] using hr

/-- Hilbert-Schmidt contraction without any dimension factor. -/
theorem norm_action_bound (A : Matrix ι ι ℂ) (U : Matrix ι κ ℂ) (c : ℝ) (hc : 0≤c)
    (hquad : (c^2 • (1 : Matrix ι ι ℂ)-Aᴴ*A).PosSemidef) :
    ‖vectorize (A*U)‖≤c*‖vectorize U‖ := by
  have hp := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U) hquad
  have hn := norm_action_sq A U
  have hu := vectorize_norm_sq U
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  change 0≤c^2*(U*Uᴴ).trace.re-energy (Aᴴ*A) U at hp
  rw [← hn,← hu] at hp
  apply (sq_le_sq₀ (norm_nonneg (vectorize (A*U))) (mul_nonneg hc (norm_nonneg (vectorize U)))).mp
  nlinarith only [hp]

/-- The stronger two-cut quadratic bound, not just B²<=4I. -/
theorem two_cut_square_relative (B : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (hup : ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B).PosSemidef) :
    ((2 : ℝ) • B-B*B).PosSemidef := by
  have hc : Commute B ((2 : ℝ) • (1 : Matrix ι ι ℂ)-B) := by
    change _=_
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  have hp := Matrix.nonneg_iff_posSemidef.mp (hc.mul_nonneg hB.nonneg hup.nonneg)
  simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one] using hp

#print axioms vectorize_add
#print axioms vectorize_sub
#print axioms inner_trace
#print axioms inner_energy
#print axioms norm_action_sq
#print axioms hermitian_cross_real
#print axioms norm_action_bound
#print axioms two_cut_square_relative
end B22Continuation.MPSProjectionHilbertSchmidt
