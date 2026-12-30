import MPSRightBufferBound

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSBufferGroundSupport
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSRightBufferBound B22Continuation.MPSCanonicalLowerBound
open B22Continuation.MPSWordSpan B22Continuation.MPSDefectTransport
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dominated_psd_ground_zero (G Q P : Matrix ι ι ℂ) (gamma : ℝ)
    (hQ : Q.PosSemidef) (hP : P.PosSemidef) (hgamma : 0<gamma)
    (hgap : (G-gamma • Q).PosSemidef) (hz : G*P=0) : Q*P=0 := by
  have hGP : (P*G).trace=0 := by rw [Matrix.trace_mul_comm,hz,Matrix.trace_zero]
  have hp := (Complex.nonneg_iff.mp (hP.trace_mul_nonneg hgap)).1
  have hq := Complex.nonneg_iff.mp (hP.trace_mul_nonneg hQ)
  have ht : (P*Q).trace.re=0 := by
    have he : 0 ≤ -gamma*(P*Q).trace.re := by
      simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
        hGP,Complex.sub_re,Complex.zero_re,Complex.real_smul,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_sub,neg_mul,Complex.neg_re] using hp
    nlinarith [hq.1]
  have htr : (P*Q).trace=0 := Complex.ext ht hq.2.symm
  exact (trace_pairing_zero_products hP hQ htr).1

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem canonical_window_ground_zero (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (k : ℕ) (i : Fin (k+1)) :
    window (excitedProjection A s) k i*groundProjection A (s+k)=0 := by
  apply annihilation_projection_product A (s+k)
  intro v hv
  exact face_annihilates_ground A (s+k) _ (canonical_window_face A s hs hspan k i) hv

theorem bufferG_ground_zero (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ) :
    leftBufferG A s a p*groundProjection A (s+(a+p)+1)=0 ∧
    rightBufferG A s a p*groundProjection A (s+(a+p)+1)=0 := by
  constructor
  · rw [leftBufferG_sum,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    exact canonical_window_ground_zero A s hs hspan (a+p+1) _
  · rw [rightBufferG_sum,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    exact canonical_window_ground_zero A s hs hspan (a+p+1) _

theorem bufferQ_psd (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    (leftBufferQ A s a p).PosSemidef ∧ (rightBufferQ A s a p).PosSemidef := by
  have hq := hermitian_idempotent_psd (excitedProjection_hermitian A (s+a))
    (excitedProjection_idempotent A (s+a))
  exact ⟨castMat_psd (Nat.add_assoc s a (p+1)) (rightPad_psd hq (p+1)),
    castMat_psd (Nat.add_assoc s a (p+1)) (leftPad_psd hq (p+1))⟩

/-- Derived for the literal embedded MPS buffers; not added as an assumption. -/
theorem bufferQ_ground_zero (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ) :
    leftBufferQ A s a p*groundProjection A (s+(a+p)+1)=0 ∧
    rightBufferQ A s a p*groundProjection A (s+(a+p)+1)=0 := by
  obtain ⟨gamma,hgamma,hgap⟩ := canonicalParent_lower_bound A s hs hspan a
  have hp := hermitian_idempotent_psd (groundProjection_hermitian A (s+(a+p)+1))
    (groundProjection_idempotent A (s+(a+p)+1))
  have hg := bufferG_ground_zero A s hs hspan a p
  have hq := bufferQ_psd A s a p
  exact ⟨dominated_psd_ground_zero _ _ _ gamma hq.1 hp hgamma (leftBuffer_gap A s a p gamma hgap) hg.1,
    dominated_psd_ground_zero _ _ _ gamma hq.2 hp hgamma (rightBuffer_gap A s a p gamma hgap) hg.2⟩

def bufferFilter (A : σ → Matrix b b ℂ) (s a p : ℕ) :=
  (1-leftBufferQ A s a p)*(1-rightBufferQ A s a p)

/-- Holds without a disjointness assumption. The filter is not claimed to be
an orthogonal projection until physical disjointness/commutation is established. -/
theorem bufferFilter_preserves_ground (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ) :
    bufferFilter A s a p*groundProjection A (s+(a+p)+1)=groundProjection A (s+(a+p)+1) ∧
    (bufferFilter A s a p)ᴴ*groundProjection A (s+(a+p)+1)=groundProjection A (s+(a+p)+1) := by
  have hz := bufferQ_ground_zero A s hs hspan a p
  have hL : (1-leftBufferQ A s a p)*groundProjection A (s+(a+p)+1)=groundProjection A (s+(a+p)+1) := by
    rw [Matrix.sub_mul,Matrix.one_mul,hz.1,sub_zero]
  have hR : (1-rightBufferQ A s a p)*groundProjection A (s+(a+p)+1)=groundProjection A (s+(a+p)+1) := by
    rw [Matrix.sub_mul,Matrix.one_mul,hz.2,sub_zero]
  have hq := bufferQ_psd A s a p
  have hLH := Matrix.isHermitian_one.sub hq.1.isHermitian
  have hRH := Matrix.isHermitian_one.sub hq.2.isHermitian
  constructor
  · rw [bufferFilter,Matrix.mul_assoc,hR,hL]
  · rw [bufferFilter,Matrix.conjTranspose_mul,hLH.eq,hRH.eq,Matrix.mul_assoc,hL,hR]

theorem filtered_witness_ground_orthogonal (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    let X := bufferFilter A s a p*normalizedDensity C*(bufferFilter A s a p)ᴴ
    X.PosSemidef ∧ X*groundProjection A (s+(a+p)+1)=0 := by
  have ht := raw_trace_positive A (s+(a+p)) _ C hC
  have hn := normalized_psd_trace C hC.1 (fun hz => by simpa [hz] using ht)
  have hCQ := (face_left_right (excitedProjection_idempotent A (s+(a+p)+1)) hC.2.1).2
  have hCP : C*groundProjection A (s+(a+p)+1)=0 := by
    calc
      _ = (C*excitedProjection A (s+(a+p)+1))*groundProjection A (s+(a+p)+1) := by rw [hCQ]
      _ = 0 := by rw [Matrix.mul_assoc,excited_ground_zero,Matrix.mul_zero]
  have hnP : normalizedDensity C*groundProjection A (s+(a+p)+1)=0 := by
    simp only [normalizedDensity,Matrix.smul_mul,hCP,smul_zero]
  constructor
  · exact hn.1.mul_mul_conjTranspose_same _
  · rw [Matrix.mul_assoc, (bufferFilter_preserves_ground A s hs hspan a p).2,
      Matrix.mul_assoc,hnP,Matrix.mul_zero]

#print axioms dominated_psd_ground_zero
#print axioms canonical_window_ground_zero
#print axioms bufferG_ground_zero
#print axioms bufferQ_psd
#print axioms bufferQ_ground_zero
#print axioms bufferFilter_preserves_ground
#print axioms filtered_witness_ground_orthogonal
end B22Continuation.MPSBufferGroundSupport
