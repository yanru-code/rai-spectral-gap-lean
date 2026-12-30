import MPSRawBufferPenalty

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawBufferFaceTransport
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSWordSpan B22Continuation.MPSLocalParent
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSDefectTransport B22Continuation.MPSRawNearOptimalFace
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSRawBufferPenalty
open B22Continuation.MPSRawSecondMomentBound B22Continuation.MPSRawFixedCertificate
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawMomentTransport
open B22Continuation.MPSCanonicalState B22Continuation.MPSBetaOptimization
open B22Continuation.MPSRawSDPLinearCoordinates B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSOpenAtLength
open B22Continuation.MPSManuscriptBeta
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem cast_face {u v : ℕ} (e : u=v) (A : σ → Matrix b b ℂ)
    (B : Matrix (Word σ u) (Word σ u) ℂ)
    (hB : B=excitedProjection A u*B*excitedProjection A u) :
    castMat e B=excitedProjection A v*castMat e B*excitedProjection A v := by cases e;exact hB

theorem canonical_block_on_face (A : σ → Matrix b b ℂ) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (ell N : ℕ) (hell : s≤ell) (hfit : ell≤N)
    (j : Fin (N-ell+1)) :
    blockWindow (excitedProjection A ell) N hfit j=
      excitedProjection A N*blockWindow (excitedProjection A ell) N hfit j*excitedProjection A N := by
  exact cast_face (show ell+(N-ell)=N by omega) A _
    (canonical_window_face A ell (by omega) (fun m hm => hspan m (by omega)) (N-ell) j)

theorem raw_penalty_on_face (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (a : ℕ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hsep : 2*(s+a)+2≤N) :
    rawBufferPenalty A (s+a) h N (by omega) hsep=
      excitedProjection A N*rawBufferPenalty A (s+a) h N (by omega) hsep*excitedProjection A N := by
  have hL := canonical_block_on_face A s hs hspan (s+a) N (by omega) (by omega) 0
  have hR := canonical_block_on_face A s hs hspan (s+a) N (by omega) (by omega) ⟨N-(s+a),by omega⟩
  have hBL := physical_window_on_face A rho hrho h hh hff N (by omega) (leftCutIndex (s+a) N (by omega) hsep)
  have hBR := physical_window_on_face A rho hrho h hh hff N (by omega) (rightCutIndex (s+a) N (by omega) hsep)
  simpa only [rawBufferPenalty,BL,BR,Matrix.mul_add,Matrix.add_mul] using
    congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) hL hR) hBL) hBR

/-- The same actual near-optimal Q-face matrix has the complete first and
second moments and a fixed-buffer penalty bound. Neither Tr(C)=1 nor a
uniform beta bound is assumed. -/
theorem near_optimal_buffer_moments (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤) (a r : ℕ) (hR : s≤r+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (hne : h≠0)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (h2R : 2≤r+1)
    (kappa : ℝ) (hkappa : 0<kappa) (Y : Matrix (Word σ r) (Word σ r) ℂ)
    (hcert : (manuscriptSlack A s r hR h h2R kappa Y).PosSemidef) :
    ∃ gamma : ℝ,0<gamma ∧ ∀ (n : ℕ) (hn : 3≤n) (hfit : r+1≤n+1)
      (hsep : 2*(s+a)+2≤n+1) (zeta : ℝ),0<zeta →
      ∃ C ∈ rawFeasible A n (prefixH h hh n hn),
        (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta ∧
        (C*openAt h (n+1) (by omega)).trace=(n : ℂ) ∧
        (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
          (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4 ∧
        (C*rawBufferPenalty A (s+a) h (n+1) (by omega) hsep).trace.re≤
          2*((a+1 : ℕ)*((r : ℝ)/(kappa*(r+1-s+1 : ℕ)))/gamma)+2 := by
  obtain ⟨gamma,hgamma,hbound⟩ := fixed_buffer_penalty_bound A s hs hspan a r hR h h2R kappa hkappa Y hcert
  refine ⟨gamma,hgamma,?_⟩
  intro n hn hfit hsep zeta hzeta
  obtain ⟨_,_,_,_,hnear⟩ := original_raw_strong_duality h hh hne hup n hn
  obtain ⟨C,hC,hobj⟩ := hnear zeta hzeta
  obtain ⟨hf,hval⟩ := full_raw_to_face A rho hrho h hh hup hff n hn C hC
  obtain ⟨hE,hM⟩ := face_preserves_first_second_moments A rho hrho h hh hff n hn C
  refine ⟨_,hf,?_,?_,?_,?_⟩
  · rwa [hval]
  · rw [hE];exact full_raw_first_moment h n hn C hC
  · rw [hM,hval];exact full_raw_second_moment_bound h hh hup n hn C hC
  · rw [face_trace_pairing _ C _ (excitedProjection_hermitian A (n+1))
      (raw_penalty_on_face A rho hrho s hs hspan a h hh hff (n+1) hsep)]
    exact hbound n hn hfit hsep C hC

#print axioms cast_face
#print axioms canonical_block_on_face
#print axioms raw_penalty_on_face
#print axioms near_optimal_buffer_moments
end B22Continuation.MPSRawBufferFaceTransport
