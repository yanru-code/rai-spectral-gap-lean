import MPSFixedBufferBound

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 350000
set_option autoImplicit false
namespace B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSDefectTransport B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSWordSpan
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def normalizedDensity (C : Matrix ι ι ℂ) := (C.trace.re)⁻¹ • C

theorem psd_trace_re_pos (C : Matrix ι ι ℂ) (hC : C.PosSemidef) (hne : C≠0) :
    0<C.trace.re := by
  have ht : C.trace≠0 := fun hz => hne (hC.trace_eq_zero_iff.mp hz)
  have hp : (0 : ℂ)<C.trace := lt_of_le_of_ne hC.trace_nonneg ht.symm
  exact (Complex.pos_iff.mp hp).1

theorem normalized_psd_trace (C : Matrix ι ι ℂ) (hC : C.PosSemidef) (hne : C≠0) :
    (normalizedDensity C).PosSemidef ∧ (normalizedDensity C).trace=1 := by
  have ht := psd_trace_re_pos C hC hne
  refine ⟨hC.smul (inv_nonneg.mpr ht.le),?_⟩
  have him : C.trace.im=0 := (Complex.nonneg_iff.mp hC.trace_nonneg).2.symm
  apply Complex.ext <;>
    simp [normalizedDensity,Matrix.trace_smul,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,him,inv_mul_cancel₀ ht.ne']

theorem normalization_pairing (C B : Matrix ι ι ℂ) (ht : C.trace.re≠0) :
    C.trace.re*(normalizedDensity C*B).trace.re=(C*B).trace.re := by
  simp only [normalizedDensity,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]

theorem normalization_face (C Q : Matrix ι ι ℂ) (hface : C=Q*C*Q) :
    normalizedDensity C=Q*normalizedDensity C*Q := by
  calc
    _ = (C.trace.re)⁻¹ • (Q*C*Q) := congrArg (fun X => (C.trace.re)⁻¹ • X) hface
    _ = _ := by simp only [normalizedDensity,Matrix.mul_smul,Matrix.smul_mul]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem raw_trace_positive (A : σ → Matrix b b ℂ) (n : ℕ)
    (G : HermitianMatrix (Word σ (n+1)))
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ rawFeasible A n G) :
    0<C.trace.re := by
  apply psd_trace_re_pos C hC.1
  intro hz
  have ht := hC.2.2.1
  rw [hz,Matrix.zero_mul,Matrix.trace_zero] at ht
  exact zero_ne_one ht

theorem normalized_window_equation (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ)
    (C : Matrix (Word σ (s+k+1)) (Word σ (s+k+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+k) (actualG A s (s+k) (by omega)))
    (i : Fin (k+2)) :
    ((k+2 : ℕ) : ℝ)*C.trace.re*
      (normalizedDensity C*window (excitedProjection A s) (k+1) i).trace.re=1 := by
  rw [mul_assoc,normalization_pairing C _ (raw_trace_positive A (s+k) _ C hC).ne']
  have hn := congrArg Complex.re (canonical_defect_normalization A s hs hspan k C hC i)
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.one_re] using hn

/-- The diverging scale is m*Tr(C), not just the number m of windows. -/
theorem normalized_fixed_buffer_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a : ℕ) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ p
      (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
      C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
      gamma*(((a+p+2 : ℕ) : ℝ)*C.trace.re)*
        (normalizedDensity C*leftBufferQ A s a p).trace.re ≤ ((a+1 : ℕ) : ℝ) := by
  obtain ⟨gamma,hgamma,hbound⟩ := fixed_buffer_weight_bound A s hs hspan a
  refine ⟨gamma,hgamma,fun p C hC => ?_⟩
  have hn := normalization_pairing C (leftBufferQ A s a p)
    (raw_trace_positive A (s+(a+p)) _ C hC).ne'
  calc
    _ = ((a+p+2 : ℕ) : ℝ)*gamma*(C*leftBufferQ A s a p).trace.re := by rw [← hn]; ring
    _ ≤ _ := hbound p C hC

#print axioms psd_trace_re_pos
#print axioms normalized_psd_trace
#print axioms normalization_pairing
#print axioms normalization_face
#print axioms raw_trace_positive
#print axioms normalized_window_equation
#print axioms normalized_fixed_buffer_bound
end B22Continuation.MPSNormalizedBuffer
