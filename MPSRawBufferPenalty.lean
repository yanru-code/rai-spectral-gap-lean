import MPSRawFixedCertificate

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawBufferPenalty
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSRawPairPlacement B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSRawFixedCertificate B22Continuation.MPSRawStrongDuality
open B22Continuation.MPSLocalParent B22Continuation.MPSOpenAtLength
open B22Continuation.MPSGroundProjection B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSCoreInterfaceEnergyLocalization B22Continuation.MPSPaddingTransport
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.PSDTraceSupport
open B22Continuation.MPSCenteredBlockPlacement B22Continuation.MPSActualInterfaceCompression
open B22Continuation.MPSPhysicalGNSPreparation
open B22Continuation.MPSCanonicalLowerBound B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def rawBufferPenalty (A : σ → Matrix b b ℂ) (ell : ℕ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hell : 2≤ell) (hsep : 2*ell+2≤N) :
    Matrix (Word σ N) (Word σ N) ℂ :=
  blockWindow (excitedProjection A ell) N (by omega) 0+
  blockWindow (excitedProjection A ell) N (by omega) ⟨N-ell,by omega⟩+
  BL h ell N hell hsep+BR h ell N hell hsep

theorem rawBufferPenalty_psd (A : σ → Matrix b b ℂ) (ell : ℕ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (N : ℕ) (hell : 2≤ell) (hsep : 2*ell+2≤N) :
    (rawBufferPenalty A ell h N hell hsep).PosSemidef := by
  have hq := hermitian_idempotent_psd (excitedProjection_hermitian A ell)
    (excitedProjection_idempotent A ell)
  have hL := castMat_psd (show ell+(N-ell)=N by omega) (window_psd hq (N-ell) 0)
  have hR := castMat_psd (show ell+(N-ell)=N by omega)
    (window_psd hq (N-ell) ⟨N-ell,by omega⟩)
  exact ((hL.add hR).add (physicalWindow_psd h hh N (by omega) _)).add
    (physicalWindow_psd h hh N (by omega) _)

theorem raw_penalty_trace (A : σ → Matrix b b ℂ) (ell : ℕ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n)
    (hell : 2≤ell) (hsep : 2*ell+2≤n+1)
    (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) (hC : C ∈ fullRawFeasible h n hn) :
    (C*rawBufferPenalty A ell h (n+1) hell hsep).trace.re=
      2*(C*blockWindow (excitedProjection A ell) (n+1) (by omega) 0).trace.re+2 := by
  have hq := block_pairing_constant (excitedProjection A ell) n (by omega) C hC.2.2
    ⟨n+1-ell,by omega⟩
  have hl := physical_pairing_constant h n hn C hC.2.2 (leftCutIndex ell (n+1) hell hsep)
  have hr := physical_pairing_constant h n hn C hC.2.2 (rightCutIndex ell (n+1) hell hsep)
  change (C*physicalWindow h (n+1) (by omega) _).trace=_ at hl hr
  rw [hC.2.1] at hl hr
  simp only [rawBufferPenalty,BL,BR,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  rw [hq,hl,hr]
  norm_num
  ring

/-- Fixed buffer length, fixed attained positive certificate. The constant
does not depend on the larger physical block, C, or Tr(C). The canonical
finite gap is derived, and may depend on the fixed buffer length. -/
theorem fixed_buffer_penalty_bound (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (a r : ℕ) (hR : s≤r+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (h2R : 2≤r+1)
    (kappa : ℝ) (hkappa : 0<kappa) (Y : Matrix (Word σ r) (Word σ r) ℂ)
    (hcert : (manuscriptSlack A s r hR h h2R kappa Y).PosSemidef) :
    ∃ gamma : ℝ,0<gamma ∧ ∀ (n : ℕ) (hn : 3≤n) (hfit : r+1≤n+1)
      (hsep : 2*(s+a)+2≤n+1) (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ),
      C ∈ fullRawFeasible h n hn →
      (C*rawBufferPenalty A (s+a) h (n+1) (by omega) hsep).trace.re≤
        2*((a+1 : ℕ)*((r : ℝ)/(kappa*(r+1-s+1 : ℕ)))/gamma)+2 := by
  obtain ⟨gamma,hgamma,hgap⟩ := canonicalParent_lower_bound A s hs hspan a
  refine ⟨gamma,hgamma,?_⟩
  intro n hn hfit hsep C hC
  have hplace := castMat_psd (show s+a+((n+1)-(s+a))=n+1 by omega)
    (window_psd hgap ((n+1)-(s+a)) 0)
  have hp := trace_pairing_re_nonneg hC.1 hplace
  have he : blockWindow (canonicalParent A s a-gamma • excitedProjection A (s+a)) (n+1) (by omega) 0=
      blockWindow (canonicalParent A s a) (n+1) (by omega) 0-
        gamma • blockWindow (excitedProjection A (s+a)) (n+1) (by omega) 0 := by
    have hreal1 : gamma • excitedProjection A (s+a)=(gamma : ℂ) • excitedProjection A (s+a) := by
      ext i j
      exact Complex.real_smul
    have hreal2 : gamma • blockWindow (excitedProjection A (s+a)) (n+1) (by omega) 0=
        (gamma : ℂ) • blockWindow (excitedProjection A (s+a)) (n+1) (by omega) 0 := by
      ext i j
      exact Complex.real_smul
    rw [hreal1,hreal2]
    simp only [blockWindow,← placementHom_apply,← castHom_apply,map_sub,map_smul]
  change 0≤(C*blockWindow (canonicalParent A s a-gamma • excitedProjection A (s+a))
    (n+1) (by omega) 0).trace.re at hp
  rw [he] at hp
  have hG : (C*blockWindow (canonicalParent A s a) (n+1) (by omega) 0).trace=
      (a+1 : ℕ)*(C*blockWindow (manuscriptQ A s) (n+1) (by omega) 0).trace := by
    have hx := block_trace_openAt (manuscriptQ A s) (s+a) (by omega) n (by omega) C hC.2.2
    rw [show s+a-s+1=a+1 by omega] at hx
    rw [openAt_add] at hx
    simpa only [manuscriptQ_eq,canonicalParent] using hx
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at hp
  have hGre := congrArg Complex.re hG
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at hGre
  have hd := fixed_certificate_density_bound A s r hR h h2R kappa hkappa Y hcert n hn hfit C hC
  have hm := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (a+1) : (0 : ℝ)≤(a+1 : ℕ))
  rw [raw_penalty_trace A (s+a) h n hn (by omega) hsep C hC]
  have hq : (C*blockWindow (excitedProjection A (s+a)) (n+1) (by omega) 0).trace.re≤
      (a+1 : ℕ)*((r : ℝ)/(kappa*(r+1-s+1 : ℕ)))/gamma := by
    apply (le_div_iff₀ hgamma).mpr
    nlinarith only [hp,hGre,hm]
  linarith

#print axioms rawBufferPenalty_psd
#print axioms raw_penalty_trace
#print axioms fixed_buffer_penalty_bound
end B22Continuation.MPSRawBufferPenalty
