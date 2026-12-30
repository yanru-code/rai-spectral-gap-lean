import MPSPaddingTransport
import MPSCanonicalLowerBound

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 350000
namespace B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSCanonicalLowerBound B22Continuation.MPSWordSpan
open B22Continuation.MPSDefectTransport B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Buffer length ell=s+a is fixed. Right padding p+1 varies the full volume. -/
def leftBufferQ (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ :=
  castMat (Nat.add_assoc s a (p+1)) (rightPad (excitedProjection A (s+a)) (p+1))

def leftBufferG (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ :=
  castMat (Nat.add_assoc s a (p+1)) (rightPad (canonicalParent A s a) (p+1))

theorem leftBufferG_sum (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    leftBufferG A s a p=∑ i : Fin (a+1), window (excitedProjection A s) (a+p+1) (i.castLE (by omega)) := by
  exact rightPad_openHamiltonian (excitedProjection A s) a (p+1)

theorem leftBuffer_gap (A : σ → Matrix b b ℂ) (s a p : ℕ) (gamma : ℝ)
    (hgap : (canonicalParent A s a-gamma • excitedProjection A (s+a)).PosSemidef) :
    (leftBufferG A s a p-gamma • leftBufferQ A s a p).PosSemidef := by
  have h := castMat_psd (Nat.add_assoc s a (p+1)) (rightPad_psd hgap (p+1))
  rw [rightPad_sub,rightPad_smul,castMat_sub,castMat_smul] at h
  exact h

/-- The SAME gamma works for the fixed buffer at every padded volume.
This is not a uniform gap theorem for the full Hamiltonian G_R. -/
theorem fixed_buffer_gap_exists (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a : ℕ) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ p, (leftBufferG A s a p-gamma • leftBufferQ A s a p).PosSemidef := by
  obtain ⟨gamma,hgamma,hgap⟩ := canonicalParent_lower_bound A s hs hspan a
  exact ⟨gamma,hgamma,fun p => leftBuffer_gap A s a p gamma hgap⟩

theorem buffer_trace_normalization (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    ((a+p+2 : ℕ) : ℝ) * (C*leftBufferG A s a p).trace.re=((a+1 : ℕ) : ℝ) := by
  have hn := canonical_defect_normalization A s hs hspan (a+p) C hC
  have he : ((a+p+2 : ℕ) : ℂ) * (C*leftBufferG A s a p).trace=((a+1 : ℕ) : ℂ) := by
    rw [leftBufferG_sum,Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
    simp only [hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hre := congrArg Complex.re he
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using hre

theorem buffer_weight_unnormalized (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ) (gamma : ℝ)
    (hgap : (leftBufferG A s a p-gamma • leftBufferQ A s a p).PosSemidef)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    ((a+p+2 : ℕ) : ℝ) * gamma * (C*leftBufferQ A s a p).trace.re ≤ ((a+1 : ℕ) : ℝ) := by
  have hp := (Complex.nonneg_iff.mp (hC.1.trace_mul_nonneg hgap)).1
  have hh : 0 ≤ (C*leftBufferG A s a p).trace.re-gamma*(C*leftBufferQ A s a p).trace.re := by
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hp
  have hb : gamma*(C*leftBufferQ A s a p).trace.re ≤ (C*leftBufferG A s a p).trace.re := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (a+p+2) : (0 : ℝ) ≤ (a+p+2 : ℕ))
  rw [buffer_trace_normalization A s hs hspan a p C hC] at hm
  simpa only [mul_assoc] using hm

/-- Actual fixed-ell boundary weight estimate for ALL feasible C, including
the beta=0 witness. No large-R auxiliary gap is hypothesized. -/
theorem fixed_buffer_weight_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a : ℕ) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ p
      (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
      C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
      ((a+p+2 : ℕ) : ℝ) * gamma * (C*leftBufferQ A s a p).trace.re ≤ ((a+1 : ℕ) : ℝ) := by
  obtain ⟨gamma,hgamma,hgap⟩ := fixed_buffer_gap_exists A s hs hspan a
  exact ⟨gamma,hgamma,fun p C hC => buffer_weight_unnormalized A s hs hspan a p gamma (hgap p) C hC⟩

#print axioms leftBufferG_sum
#print axioms leftBuffer_gap
#print axioms fixed_buffer_gap_exists
#print axioms buffer_trace_normalization
#print axioms buffer_weight_unnormalized
#print axioms fixed_buffer_weight_bound
end B22Continuation.MPSFixedBufferBound
