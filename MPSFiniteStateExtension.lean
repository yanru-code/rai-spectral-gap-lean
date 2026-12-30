import MPSActualCutMoments

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSFiniteStateExtension
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.PSDTraceSupport
open B22Continuation.QFaceBoundaryBounds
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Attach the maximally mixed single-site state, a genuine density extension. -/
def extendRight {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) :=
  ((Fintype.card σ : ℝ)⁻¹) • embedRight C
def extendLeft {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) :=
  ((Fintype.card σ : ℝ)⁻¹) • embedLeft C

theorem traceRight_real_smul {n : ℕ} (r : ℝ) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    traceRight (r • C)=r • traceRight C := by
  ext u v
  simp only [traceRight,partialTraceRight,Matrix.submatrix_apply,Matrix.smul_apply,Finset.smul_sum]

theorem traceLeft_real_smul {n : ℕ} (r : ℝ) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    traceLeft (r • C)=r • traceLeft C := by
  ext u v
  simp only [traceLeft,partialTraceLeft,Matrix.submatrix_apply,Matrix.smul_apply,Finset.smul_sum]

theorem traceRight_embedRight {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) :
    traceRight (embedRight C)=(Fintype.card σ : ℝ) • C := by
  ext u v
  simp [traceRight,embedRight,partialTraceRight,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,nsmul_eq_mul]

theorem traceLeft_embedLeft {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) :
    traceLeft (embedLeft C)=(Fintype.card σ : ℝ) • C := by
  ext u v
  simp [traceLeft,embedLeft,partialTraceLeft,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.one_apply,Matrix.smul_apply,Complex.real_smul,nsmul_eq_mul]

theorem extension_marginals {n : ℕ} (hc : 0<Fintype.card σ)
    (C : Matrix (Word σ n) (Word σ n) ℂ) :
    traceRight (extendRight C)=C ∧ traceLeft (extendLeft C)=C := by
  have hn : (Fintype.card σ : ℝ)≠0 := by exact_mod_cast hc.ne'
  constructor
  · rw [extendRight,traceRight_real_smul,traceRight_embedRight,smul_smul,inv_mul_cancel₀ hn,one_smul]
  · rw [extendLeft,traceLeft_real_smul,traceLeft_embedLeft,smul_smul,inv_mul_cancel₀ hn,one_smul]

theorem extensions_psd {n : ℕ} (C : Matrix (Word σ n) (Word σ n) ℂ) (hC : C.PosSemidef) :
    (extendRight C).PosSemidef ∧ (extendLeft C).PosSemidef := by
  have hn : (0 : ℝ) ≤ (Fintype.card σ : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  exact ⟨(embedRight_psd hC).smul hn,(embedLeft_psd hC).smul hn⟩

theorem extensions_preserve_trace {n : ℕ} (hc : 0<Fintype.card σ)
    (C : Matrix (Word σ n) (Word σ n) ℂ) :
    (extendRight C).trace=C.trace ∧ (extendLeft C).trace=C.trace := by
  have hn : (Fintype.card σ : ℂ)≠0 := by exact_mod_cast hc.ne'
  constructor
  · simp only [extendRight,Matrix.trace_smul,embedRight,trace_submatrix_equiv,Matrix.trace_kronecker,
      Matrix.trace_one,Complex.real_smul]
    simp only [smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    field_simp
  · simp only [extendLeft,Matrix.trace_smul,embedLeft,trace_submatrix_equiv,Matrix.trace_kronecker,
      Matrix.trace_one,Complex.real_smul]
    simp only [smul_eq_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
    field_simp

theorem extensions_local_expectations {n : ℕ} (hc : 0<Fintype.card σ)
    (C B : Matrix (Word σ n) (Word σ n) ℂ) :
    (extendRight C*embedRight B).trace=(C*B).trace ∧
    (extendLeft C*embedLeft B).trace=(C*B).trace := by
  constructor
  · rw [← traceRight_pairing,(extension_marginals hc C).1]
  · rw [← traceLeft_pairing,(extension_marginals hc C).2]

/-- Two-site centered extension, exact density and exact central marginal. -/
theorem centered_extension {n : ℕ} (hc : 0<Fintype.card σ)
    (C : Matrix (Word σ n) (Word σ n) ℂ) (hC : C.PosSemidef) (htrace : C.trace=1) :
    let X := extendRight (extendLeft C)
    X.PosSemidef ∧ X.trace=1 ∧ traceLeft (traceRight X)=C := by
  have hl := (extensions_psd C hC).2
  refine ⟨(extensions_psd (extendLeft C) hl).1,?_,?_⟩
  · rw [(extensions_preserve_trace hc (extendLeft C)).1,(extensions_preserve_trace hc C).2,htrace]
  · rw [(extension_marginals hc (extendLeft C)).1,(extension_marginals hc C).2]

#print axioms extension_marginals
#print axioms extensions_psd
#print axioms extensions_preserve_trace
#print axioms extensions_local_expectations
#print axioms centered_extension
end B22Continuation.MPSFiniteStateExtension
