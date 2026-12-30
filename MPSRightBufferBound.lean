import MPSNormalizedBuffer

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSRightBufferBound
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSCanonicalLowerBound B22Continuation.MPSWordSpan
open B22Continuation.MPSDefectTransport B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSNormalizedBuffer
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def leftPad {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (p : ℕ) → Matrix (Word σ (n+p)) (Word σ (n+p)) ℂ
  | 0 => B
  | p+1 => embedLeft (leftPad B p)

theorem castMat_embedLeft {a c : ℕ} (h : a=c) (B : Matrix (Word σ a) (Word σ a) ℂ) :
    castMat (congrArg Nat.succ h) (embedLeft B)=embedLeft (castMat h B) := by cases h; rfl

theorem embedLeft_sub {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    embedLeft (B-C)=embedLeft B-embedLeft C := by
  ext u v
  simp only [embedLeft,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.sub_apply,mul_sub]

theorem embedLeft_smul {n : ℕ} (c : ℝ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    embedLeft (c • B)=c • embedLeft B := by
  ext u v
  simp only [embedLeft,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,mul_smul_comm]

theorem leftPad_psd {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ} (hB : B.PosSemidef) :
    ∀ p, (leftPad B p).PosSemidef := by
  intro p
  induction p with
  | zero => exact hB
  | succ p ih => exact embedLeft_psd ih

theorem leftPad_sub {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, leftPad (B-C) p=leftPad B p-leftPad C p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [leftPad,ih,embedLeft_sub]; rfl

theorem leftPad_smul {n : ℕ} (c : ℝ) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, leftPad (c • B) p=c • leftPad B p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [leftPad,ih,embedLeft_smul]; rfl

theorem leftPad_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, leftPad (∑ i, B i) p=∑ i, leftPad (B i) p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [leftPad,ih,embedLeft_sum]; rfl

theorem leftPad_window {s : ℕ} (h : Matrix (Word σ s) (Word σ s) ℂ) (k : ℕ) (i : Fin (k+1)) :
    ∀ p, castMat (Nat.add_assoc s k p) (leftPad (window h k i) p)=
      window h (k+p) ⟨i.val+p,by omega⟩ := by
  intro p
  induction p with
  | zero =>
    change window h k i=window h k _
    congr 1
  | succ p ih =>
    change castMat (congrArg Nat.succ (Nat.add_assoc s k p))
      (embedLeft (leftPad (window h k i) p))=window h (k+(p+1)) _
    rw [castMat_embedLeft (Nat.add_assoc s k p),ih]
    have hi : (⟨i.val+(p+1),by omega⟩ : Fin (k+(p+1)+1))=
        (⟨i.val+p,by omega⟩ : Fin (k+p+1)).succ := by apply Fin.ext; rfl
    rw [hi]
    exact (window_succ h (k+p) _).symm

def rightBufferQ (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ :=
  castMat (Nat.add_assoc s a (p+1)) (leftPad (excitedProjection A (s+a)) (p+1))

def rightBufferG (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ :=
  castMat (Nat.add_assoc s a (p+1)) (leftPad (canonicalParent A s a) (p+1))

theorem rightBufferG_sum (A : σ → Matrix b b ℂ) (s a p : ℕ) :
    rightBufferG A s a p=∑ i : Fin (a+1), window (excitedProjection A s) (a+p+1) ⟨i.val+(p+1),by omega⟩ := by
  unfold rightBufferG canonicalParent openHamiltonian
  rw [leftPad_sum,castMat_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact leftPad_window (excitedProjection A s) a i (p+1)

theorem rightBuffer_gap (A : σ → Matrix b b ℂ) (s a p : ℕ) (gamma : ℝ)
    (hgap : (canonicalParent A s a-gamma • excitedProjection A (s+a)).PosSemidef) :
    (rightBufferG A s a p-gamma • rightBufferQ A s a p).PosSemidef := by
  have h := castMat_psd (Nat.add_assoc s a (p+1)) (leftPad_psd hgap (p+1))
  rw [leftPad_sub,leftPad_smul,castMat_sub,castMat_smul] at h
  exact h

theorem right_buffer_trace_normalization (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a p : ℕ)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    ((a+p+2 : ℕ) : ℝ)*(C*rightBufferG A s a p).trace.re=((a+1 : ℕ) : ℝ) := by
  have hn := canonical_defect_normalization A s hs hspan (a+p) C hC
  have he : ((a+p+2 : ℕ) : ℂ)*(C*rightBufferG A s a p).trace=((a+1 : ℕ) : ℂ) := by
    rw [rightBufferG_sum,Matrix.mul_sum,Matrix.trace_sum,Finset.mul_sum]
    simp only [hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have hre := congrArg Complex.re he
  simpa only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] using hre

/-- Both boundary estimates use the SAME finite-buffer gamma. -/
theorem two_buffer_weight_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2 ≤ s)
    (hspan : ∀ m, s-1 ≤ m → wordSpan A m=⊤) (a : ℕ) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ p
      (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
      C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
      gamma*(((a+p+2 : ℕ) : ℝ)*C.trace.re)*
        (normalizedDensity C*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re ≤
          2*((a+1 : ℕ) : ℝ) := by
  obtain ⟨gamma,hgamma,hgap⟩ := canonicalParent_lower_bound A s hs hspan a
  refine ⟨gamma,hgamma,fun p C hC => ?_⟩
  have hleft := buffer_weight_unnormalized A s hs hspan a p gamma (leftBuffer_gap A s a p gamma hgap) C hC
  have hg := rightBuffer_gap A s a p gamma hgap
  have hp := (Complex.nonneg_iff.mp (hC.1.trace_mul_nonneg hg)).1
  have hh : 0 ≤ (C*rightBufferG A s a p).trace.re-gamma*(C*rightBufferQ A s a p).trace.re := by
    simpa only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
      Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] using hp
  have hm := mul_le_mul_of_nonneg_left (show gamma*(C*rightBufferQ A s a p).trace.re ≤
    (C*rightBufferG A s a p).trace.re by linarith) (Nat.cast_nonneg (a+p+2) : (0 : ℝ) ≤ (a+p+2 : ℕ))
  rw [right_buffer_trace_normalization A s hs hspan a p C hC] at hm
  have hpair := normalization_pairing C (leftBufferQ A s a p+rightBufferQ A s a p)
    (raw_trace_positive A (s+(a+p)) _ C hC).ne'
  calc
    _ = ((a+p+2 : ℕ) : ℝ)*gamma*(C*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re := by
      rw [← hpair]; ring
    _ ≤ _ := by
      simp only [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      nlinarith

#print axioms leftPad_window
#print axioms rightBufferG_sum
#print axioms rightBuffer_gap
#print axioms right_buffer_trace_normalization
#print axioms two_buffer_weight_bound
end B22Continuation.MPSRightBufferBound
