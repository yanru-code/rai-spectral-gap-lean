import MPSPeriodicOBCRestriction
import MPSNormalizedBuffer
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSKernelCompressionBound
open B22Continuation.MPSNormalizedBuffer B22Continuation.PSDTraceSupport
variable {i : Type*} [Fintype i] [DecidableEq i]

/-- A finite dual-cone argument. This is subsequently instantiated using
FF uniqueness; its scalar bound is not an extra physical assumption. -/
theorem compression_upper (P O H : Matrix i i ℂ) (hP : P.IsHermitian)
    (hPP : P*P=P) (hHP : H*P=0) (hO : O.IsHermitian) (bnd : ℝ)
    (htest : ∀ C : Matrix i i ℂ, C.PosSemidef → C.trace=1 → H*C=0 →
      (C*O).trace.re≤bnd) : (bnd • P-P*O*P).PosSemidef := by
  have hPOP : (P*O*P).IsHermitian := by
    simpa only [hP.eq] using (Matrix.isHermitian_conjTranspose_mul_mul P hO)
  have hHerm : (bnd • P-P*O*P).IsHermitian :=
    (hP.smul (show IsSelfAdjoint bnd from isSelfAdjoint_iff.mpr rfl)).sub hPOP
  apply Matrix.PosSemidef.of_forall_trace_mul_nonneg hHerm
  intro B hB
  let D := P*B*P
  have hD : D.PosSemidef := by
    simpa only [hP.eq] using hB.mul_mul_conjTranspose_same P
  have hDz : H*D=0 := by dsimp [D]; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hHP]; simp
  have hbound : (D*O).trace.re≤bnd*D.trace.re := by
    by_cases hd : D=0
    · simp [hd]
    · have hdpos := psd_trace_re_pos D hD hd
      obtain ⟨hDn,hDt⟩ := normalized_psd_trace D hD hd
      have hDz' : H*normalizedDensity D=0 := by
        simp only [normalizedDensity,Matrix.mul_smul,hDz,smul_zero]
      have hb := mul_le_mul_of_nonneg_left (htest _ hDn hDt hDz') hdpos.le
      rw [normalization_pairing D O hdpos.ne'] at hb
      simpa only [mul_comm] using hb
  have ht : D.trace=(P*B).trace := by
    dsimp [D]
    rw [Matrix.trace_mul_cycle,hPP]
  have hto : (P*O*P*B).trace=(D*O).trace := by
    simpa only [D,Matrix.mul_assoc] using Matrix.trace_mul_comm (P*O) (P*B)
  have hre : 0≤((bnd • P-P*O*P)*B).trace.re := by
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,
      Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,hto,← ht]
    linarith
  have hself : IsSelfAdjoint (((bnd • P-P*O*P)*B).trace) := by
    rw [isSelfAdjoint_iff,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,
      hHerm.eq,hB.isHermitian.eq,Matrix.trace_mul_comm]
  exact (Complex.re_nonneg_iff_nonneg hself).mp hre

theorem compression_norm_bound [Nonempty i]
    (P O H : Matrix i i ℂ) (hP : P.IsHermitian) (hPP : P*P=P)
    (hHP : H*P=0) (hO : O.IsHermitian) (m eps : ℝ) (heps : 0≤eps)
    (htest : ∀ C : Matrix i i ℂ, C.PosSemidef → C.trace=1 → H*C=0 →
      |(C*O).trace.re-m|≤eps) : ‖P*O*P-m • P‖≤eps := by
  have hup := compression_upper P O H hP hPP hHP hO (m+eps) (by
    intro C hC ht hz; have hb := (abs_le.mp (htest C hC ht hz)).2; linarith)
  have hneg := compression_upper P (-O) H hP hPP hHP hO.neg (-m+eps) (by
    intro C hC ht hz
    have hb := (abs_le.mp (htest C hC ht hz)).1
    simp only [Matrix.mul_neg,Matrix.trace_neg,Complex.neg_re]
    linarith)
  have hQ : (1-P).PosSemidef := hermitian_idempotent_psd
    (Matrix.isHermitian_one.sub hP) (complement_idempotent hPP)
  have hh : (P*O*P-m • P).IsHermitian := by
    have hh' : (P*O*P).IsHermitian := by
      simpa only [hP.eq] using Matrix.isHermitian_conjTranspose_mul_mul P hO
    exact hh'.sub (hP.smul (show IsSelfAdjoint m from isSelfAdjoint_iff.mpr rfl))
  have hlo : (-eps) • (1 : Matrix i i ℂ)≤P*O*P-m • P := by
    apply Matrix.le_iff.mpr
    have hb := hneg.add (hQ.smul heps)
    convert hb using 1 <;> simp only [Matrix.mul_neg,Matrix.neg_mul,sub_smul,add_smul,
      neg_smul,smul_sub,smul_neg] <;> abel
  have hhi : P*O*P-m • P≤eps • (1 : Matrix i i ℂ) := by
    apply Matrix.le_iff.mpr
    have hb := hup.add (hQ.smul heps)
    convert hb using 1 <;> simp only [sub_smul,add_smul,smul_sub] <;> abel
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi hh.isSelfAdjoint
  simpa only [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg heps,norm_one,mul_one,max_self] using hn

#print axioms compression_upper
#print axioms compression_norm_bound
end B22Continuation.MPSKernelCompressionBound
