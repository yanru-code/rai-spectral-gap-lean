import MPSLinearRawBuffer
import MPSModelBufferMoments

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Kronecker Topology
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSModelLinearBuffer
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSManuscriptCoordinates
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSPeriodicLiminfGap
open B22Continuation.MPSManuscriptStrictBeta B22Continuation.MPSLinearRawBuffer
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSRawBufferFaceTransport
open B22Continuation.MPSRawStrongDuality B22Continuation.MPSRawNearOptimalFace
open B22Continuation.MPSRawMomentTransport B22Continuation.MPSRawSecondMomentBound
open B22Continuation.MPSRawSDPLinearCoordinates B22Continuation.MPSConservativeSoundness
open B22Continuation.MPSConservativePeriodicSDP B22Continuation.MPSOpenAtLength
open B22Continuation.MPSGroundProjection B22Continuation.MPSBetaOptimization
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem original_linear_full_raw_penalty
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ T_h : ℝ,0<T_h ∧ ∃ L0 n0 : ℕ,∀ (ell : ℕ) (hell : 2≤ell),L0≤ell →
      ∀ (n : ℕ) (hn : 3≤n),n0≤n → ∀ hsep : 2*ell+2≤n+1,
      ∀ C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ,C ∈ fullRawFeasible h n hn →
      (C*rawBufferPenalty A ell h (n+1) hell hsep).trace.re≤T_h*(ell : ℝ) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨r,hR,h2R,kappa,Y,hkappa,hY,hvalue,hcert⟩ :=
    manuscript_exists_positive_certificate hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨K,hK,L0,n0,hdefect⟩ := linear_defect_from_fixed_certificate hc A rho hrpd ht hu hf s hs hspan
    h hh hup hff' hunique hl r hR kappa hkappa Y hcert
  refine ⟨2*K+2,by positivity,L0,n0,?_⟩
  intro ell hell hL n hn hn0 hsep C hC
  have hq := hdefect ell hL n hn hn0 (by omega) C hC
  rw [raw_penalty_trace A ell h n hn hell hsep C hC]
  have hel : (1 : ℝ)≤(ell : ℝ) := by exact_mod_cast (show 1≤ell by omega)
  nlinarith

/-- The actual near-optimal Q-face matrices now have ONE linear penalty
constant for ALL sufficiently large buffer lengths and all larger blocks.
Their full H² moments and original trace scales are unchanged. -/
theorem original_nearoptimal_linear_buffer_moments
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop) :
    ∃ T_h : ℝ,0<T_h ∧ ∃ L0 n0 : ℕ,∀ a : ℕ,L0≤s+a →
      ∀ (n : ℕ) (hn : 3≤n),n0≤n → ∀ hsep : 2*(s+a)+2≤n+1,
      ∀ zeta : ℝ,0<zeta → ∃ C ∈ rawFeasible A n (prefixH h hh n hn),
      (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta ∧
      (C*openAt h (n+1) (by omega)).trace=(n : ℂ) ∧
      (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
        (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4 ∧
      (C*rawBufferPenalty A (s+a) h (n+1) (by omega) hsep).trace.re≤T_h*(s+a : ℕ) := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨T_h,hT,L0,n0,hbound⟩ := original_linear_full_raw_penalty hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  refine ⟨T_h,hT,L0,n0,?_⟩
  intro a hL n hn hn0 hsep zeta hzeta
  obtain ⟨_,_,_,_,hnear⟩ := original_raw_strong_duality h hh hne hup n hn
  obtain ⟨C,hC,hobj⟩ := hnear zeta hzeta
  obtain ⟨hface,hval⟩ := full_raw_to_face A rho hrpd h hh hup hff' n hn C hC
  obtain ⟨hE,hM⟩ := face_preserves_first_second_moments A rho hrpd h hh hff' n hn C
  have hw := hbound (s+a) (by omega) hL n hn hn0 hsep C hC
  refine ⟨_,hface,?_,?_,?_,?_⟩
  · rwa [hval]
  · rw [hE];exact full_raw_first_moment h n hn C hC
  · rw [hM,hval];exact full_raw_second_moment_bound h hh hup n hn C hC
  · rw [face_trace_pairing _ C _ (excitedProjection_hermitian A (n+1))
      (raw_penalty_on_face A rho hrpd s hs hspan a h hh hff' (n+1) hsep)]
    exact hw

#print axioms original_linear_full_raw_penalty
#print axioms original_nearoptimal_linear_buffer_moments
end B22Continuation.MPSModelLinearBuffer
