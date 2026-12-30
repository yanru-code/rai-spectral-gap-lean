import MPSPhysicalWindowLocalization

noncomputable section
open Matrix
open scoped ComplexOrder
set_option maxHeartbeats 550000
set_option autoImplicit false
namespace B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSGroundProjection B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSDisjointPadding
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSPhysicalCutDecomposition
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSPhysicalWindowLocalization
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalDensity
open B22Continuation.MPSFaithfulDensity B22Continuation.MPSOpenAtLength
open B22Continuation.MPSActualBufferGeometry B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSFixedBufferBound
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem castMat_zero {c d : ℕ} (he : c=d) :
    castMat he (0 : Matrix (Word σ c) (Word σ c) ℂ)=0 := by cases he; rfl

theorem rightPad_mul {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, rightPad (B*C) p=rightPad B p*rightPad C p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    change embedRight (rightPad (B*C) p)=embedRight (rightPad B p)*embedRight (rightPad C p)
    rw [← embedRight_mul,ih]

theorem leftPad_mul {n : ℕ} (B C : Matrix (Word σ n) (Word σ n) ℂ) :
    ∀ p, leftPad (B*C) p=leftPad B p*leftPad C p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    change embedLeft (leftPad (B*C) p)=embedLeft (leftPad B p)*embedLeft (leftPad C p)
    rw [← embedLeft_mul,ih]

theorem leftPad_one (n : ℕ) : ∀ p, leftPad (1 : Matrix (Word σ n) (Word σ n) ℂ) p=1 := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih => rw [leftPad,ih,embedLeft_one]

theorem rightPad_zero (n p : ℕ) : rightPad (0 : Matrix (Word σ n) (Word σ n) ℂ) p=0 := by
  simpa only [sub_self] using rightPad_sub (0 : Matrix (Word σ n) (Word σ n) ℂ) 0 p

theorem leftPad_zero (n p : ℕ) : leftPad (0 : Matrix (Word σ n) (Word σ n) ℂ) p=0 := by
  simpa only [sub_self] using leftPad_sub (0 : Matrix (Word σ n) (Word σ n) ℂ) 0 p

/-- Derived from the original faithful virtual state and local FF expectation. -/
theorem physical_local_ground_zero (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (ell : ℕ) (hell : 2 ≤ ell) (j : Fin (ell-2+1)) :
    physicalWindow h ell hell j*groundProjection A ell=0 := by
  have hff' : (h*density A 2 (virtualWeight rho0)).trace=0 := by rwa [← localDensity_eq_gram]
  have hf := openAt_on_face A h hh (virtualWeight rho0) (virtualWeight_posDef rho0 hrho0) hff' ell hell
  have hz : openAt h ell hell*groundProjection A ell=0 := by
    apply annihilation_projection_product A ell
    intro v hv
    exact face_annihilates_ground A ell _ hf hv
  rw [openAt_window_sum] at hz
  exact psd_sum_zero_product _ (physicalWindow_psd h hh ell hell) _ hz j

theorem padded_local_ground_zero (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (ell d : ℕ) (hell : 2 ≤ ell) (j : Fin (ell-2+1)) :
    rightPad (physicalWindow h ell hell j) d*(1-rightPad (excitedProjection A ell) d)=0 ∧
    leftPad (physicalWindow h ell hell j) d*(1-leftPad (excitedProjection A ell) d)=0 := by
  have hz := physical_local_ground_zero A rho0 hrho0 h hh hff ell hell j
  have hL : 1-rightPad (excitedProjection A ell) d=rightPad (groundProjection A ell) d := by
    rw [excitedProjection,rightPad_sub,rightPad_one,sub_sub_cancel]
  have hR : 1-leftPad (excitedProjection A ell) d=leftPad (groundProjection A ell) d := by
    rw [excitedProjection,leftPad_sub,leftPad_one,sub_sub_cancel]
  constructor
  · rw [hL,← rightPad_mul,hz,rightPad_zero]
  · rw [hR,← leftPad_mul,hz,leftPad_zero]

theorem actual_left_term_filter_zero (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (s a p : ℕ) (hell : 2 ≤ s+a) (j : Fin (s+a-2+1)) :
    physicalWindow h (s+(a+p)+1) (by omega) ⟨j.val,by omega⟩*bufferFilter A s a p=0 := by
  have hz := congrArg (castMat (Nat.add_assoc s a (p+1)))
    (padded_local_ground_zero A rho0 hrho0 h hh hff (s+a) (p+1) hell j).1
  simp only [castMat_mul,castMat_sub,castMat_one,castMat_zero] at hz
  rw [physicalWindow_prefix_pad,physicalWindow_transport] at hz
  change physicalWindow h (s+(a+p)+1) _ _*(1-leftBufferQ A s a p)=0 at hz
  rw [bufferFilter,← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem actual_right_term_filter_zero (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (s a p : ℕ) (hell : 2 ≤ s+a) (hdis : 2*(s+a) ≤ s+(a+p)+1) (j : Fin (s+a-2+1)) :
    physicalWindow h (s+(a+p)+1) (by omega) ⟨j.val+(p+1),by omega⟩*bufferFilter A s a p=0 := by
  have hz := congrArg (castMat (Nat.add_assoc s a (p+1)))
    (padded_local_ground_zero A rho0 hrho0 h hh hff (s+a) (p+1) hell j).2
  simp only [castMat_mul,castMat_sub,castMat_one,castMat_zero] at hz
  rw [physicalWindow_suffix_pad,physicalWindow_transport] at hz
  change physicalWindow h (s+(a+p)+1) _ _*(1-rightBufferQ A s a p)=0 at hz
  rw [bufferFilter,actual_buffer_complements_commute A s a p hdis,← Matrix.mul_assoc,hz,Matrix.zero_mul]

theorem actual_buffer_regions_filter_zero (A : σ → Matrix b b ℂ)
    (rho0 : Matrix b b ℂ) (hrho0 : rho0.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho0).trace=0)
    (s a p : ℕ) (hell : 2 ≤ s+a) (hdis : 2*(s+a) ≤ s+(a+p)+1) :
    KL h (s+a) (s+(a+p)+1) (by omega)*bufferFilter A s a p=0 ∧
    KR h (s+a) (s+(a+p)+1) (by omega)*bufferFilter A s a p=0 := by
  constructor
  · rw [KL,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    let j : Fin (s+a-2+1) := ⟨i.val,by omega⟩
    exact actual_left_term_filter_zero A rho0 hrho0 h hh hff s a p hell j
  · rw [KR,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hb := (Finset.mem_filter.mp hi).2
    have hib := i.isLt
    let j : Fin (s+a-2+1) := ⟨i.val-(p+1),by omega⟩
    have hz := actual_right_term_filter_zero A rho0 hrho0 h hh hff s a p hell hdis j
    have he : (⟨j.val+(p+1),by omega⟩ : Fin (s+(a+p)+1-2+1))=i := by
      apply Fin.ext; dsimp [j]; omega
    rwa [he] at hz

#print axioms physical_local_ground_zero
#print axioms padded_local_ground_zero
#print axioms actual_left_term_filter_zero
#print axioms actual_right_term_filter_zero
#print axioms actual_buffer_regions_filter_zero
end B22Continuation.MPSPhysicalBufferAnnihilation
