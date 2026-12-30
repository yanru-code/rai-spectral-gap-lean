import MPSLocalStateOperatorBound
import MPSCutProjectionAlgebra

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSWeightedOrthogonality
open B22Continuation.PSDTraceSupport
variable {i j : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

/-- Convert metric orthogonality X M K=0 into a Euclidean overlap bound.
No false cancellation X K=0, no dimension-dependent Frobenius norm bound. -/
theorem overlap_bound (X M : Matrix i i ℂ) (K : Matrix i j ℂ)
    (hX : X.PosSemidef) (hM : M.IsHermitian) (hK : Kᴴ*K=1)
    (hz : X*M*K=0) (eps : ℝ) (hnorm : ‖1-M‖≤eps) :
    (X*(K*Kᴴ)).trace.re≤eps^2*X.trace.re := by
  let P := K*Kᴴ
  let E : Matrix i i ℂ := 1-M
  have hE : E.IsHermitian := Matrix.isHermitian_one.sub hM
  have hP : P.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self K
  have hPP : P*P=P := by
    change (K*Kᴴ)*(K*Kᴴ)=K*Kᴴ
    calc
      _ = K*(Kᴴ*K)*Kᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hK,Matrix.mul_one]
  have hPc : ((1 : Matrix i i ℂ)-P).PosSemidef :=
    hermitian_idempotent_psd (Matrix.isHermitian_one.sub hP) (complement_idempotent hPP)
  have hXP : X*M*P=0 := by
    change X*M*(K*Kᴴ)=0
    rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]
  have hadj : Kᴴ*M*X=0 := by
    have hh := congrArg Matrix.conjTranspose hz
    simpa only [Matrix.conjTranspose_mul,hX.isHermitian.eq,hM.eq,
      Matrix.conjTranspose_zero,Matrix.mul_assoc] using hh
  have hPM : (X*P*M).trace=0 := by
    calc
      _ = (Kᴴ*M*X*K).trace := by
        simpa only [P,Matrix.mul_assoc] using Matrix.trace_mul_comm (X*K) (Kᴴ*M)
      _ = 0 := by rw [hadj,Matrix.zero_mul,Matrix.trace_zero]
  have htrace : (X*E*P*E).trace=(X*P).trace := by
    have he : X*E*P*E=X*P-X*M*P-X*P*M+X*M*P*M := by dsimp [E]; noncomm_ring
    rw [he,hXP,Matrix.zero_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_zero,hPM,sub_zero,sub_zero,add_zero]
  have hEP : (E*E-E*P*E).PosSemidef := by
    have hp := hPc.mul_mul_conjTranspose_same E
    rw [hE.eq] at hp
    convert hp using 1 <;> noncomm_ring
  have hnormsq : (‖E‖^2 • (1 : Matrix i i ℂ)-E*E).PosSemidef := by
    have hh := Matrix.le_iff.mp (CStarAlgebra.star_mul_le_algebraMap_norm_sq E)
    simpa only [Matrix.star_eq_conjTranspose,hE.eq,Algebra.algebraMap_eq_smul_one] using hh
  have heps : ‖E‖≤eps := hnorm
  have hscalar : 0≤eps^2-‖E‖^2 := by nlinarith [norm_nonneg E]
  have hupper : (eps^2 • (1 : Matrix i i ℂ)-E*E).PosSemidef := by
    have hh := (Matrix.PosSemidef.one.smul hscalar).add hnormsq
    have he : (eps^2-‖E‖^2) • (1 : Matrix i i ℂ)+(‖E‖^2 • 1-E*E)=eps^2 • 1-E*E := by
      rw [sub_smul]; abel
    rwa [he] at hh
  have hbound : (eps^2 • (1 : Matrix i i ℂ)-E*P*E).PosSemidef := by
    have hh := hupper.add hEP
    have he : (eps^2 • (1 : Matrix i i ℂ)-E*E)+(E*E-E*P*E)=eps^2 • 1-E*P*E := by abel
    rwa [he] at hh
  have ht := (Complex.nonneg_iff.mp (hX.trace_mul_nonneg hbound)).1
  have htrace' : (X*(E*P*E)).trace=(X*P).trace := by simpa only [Matrix.mul_assoc] using htrace
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at ht
  rw [htrace'] at ht
  exact sub_nonneg.mp ht

#print axioms overlap_bound
end B22Continuation.MPSWeightedOrthogonality
