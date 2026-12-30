import MPSRawBufferFaceTransport

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSModelBufferMoments
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSGroundProjection B22Continuation.MPSCanonicalState
open B22Continuation.MPSManuscriptStrictBeta B22Continuation.MPSManuscriptBeta
open B22Continuation.MPSManuscriptCoordinates B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSInjectivityEquivalence B22Continuation.MPSRawBufferFaceTransport
open B22Continuation.MPSRawBufferPenalty B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSBetaOptimization B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Actual manuscript hypotheses imply a fixed-buffer constant for the SAME
near-optimal Q-face matrices and their FULL H² moments. No finite positive
certificate, canonical gap, or buffer estimate is added as a model assumption.
The constant may depend on the FIXED buffer length a. -/
theorem model_near_optimal_buffer_moments
    (hc : 0<Fintype.card σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosSemidef) (ht : rho.trace=1) (hu : (∑ x,A x*(A x)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : manuscriptExpectation A 2 rho h=0) (s : ℕ) (hs : 2≤s)
    (hinj : ∀ m,s-1≤m → Function.Injective (manuscriptMap A m))
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) Filter.atTop)
    (a : ℕ) :
    ∃ (r : ℕ) (T : ℝ),0<T ∧ ∀ (n : ℕ) (hn : 3≤n) (hfit : r≤n)
      (hsep : 2*(s+a)+2≤n+1) (zeta : ℝ),0<zeta →
      ∃ C ∈ rawFeasible A n (prefixH h hh n hn),
        (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta ∧
        (C*openAt h (n+1) (by omega)).trace=(n : ℂ) ∧
        (C*(openAt h (n+1) (by omega)*openAt h (n+1) (by omega))).trace.re≤
          (n : ℝ)*(C*cutoffJ h (n+1) (by omega)).trace.re+4 ∧
        (C*rawBufferPenalty A (s+a) h (n+1) (by omega) hsep).trace.re≤T := by
  have hspan : ∀ m,s-1≤m → wordSpan A m=⊤ := fun m hm =>
    wordSpan_of_boundary_injective A m ((manuscript_injective_iff A m).mp (hinj m hm))
  have hrpd := stationary_posDef A (s-1) (hspan _ le_rfl) rho hrho ht hf
  have hff' : (h*localDensity A 2 rho).trace=0 := by rwa [← all_local_expectations]
  obtain ⟨r,hR,h2R,kappa,Y,hkappa,_,_,hcert⟩ :=
    manuscript_exists_positive_certificate hc A rho hrho ht hu hf h hh hne hup hff s hs hinj hunique hl
  obtain ⟨gamma,hgamma,hnear⟩ := near_optimal_buffer_moments A rho hrpd s hs hspan a r hR
    h hh hne hup hff' h2R kappa hkappa Y hcert
  let T : ℝ := 2*((a+1 : ℕ)*((r : ℝ)/(kappa*(r+1-s+1 : ℕ)))/gamma)+2
  refine ⟨r,T,?_,?_⟩
  · dsimp [T]
    positivity
  · intro n hn hfit hsep zeta hzeta
    exact hnear n hn (by omega) hsep zeta hzeta

#print axioms model_near_optimal_buffer_moments
end B22Continuation.MPSModelBufferMoments
