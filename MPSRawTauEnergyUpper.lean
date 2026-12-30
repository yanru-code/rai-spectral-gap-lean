import MPSCommonLimitEnergyOrder
import MPSRawWitnessTauBounds
import MPSActualCutMoments

noncomputable section
open Matrix Filter SemidefiniteProgram
open scoped Kronecker ComplexOrder MatrixOrder Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawTauEnergyUpper
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredMarginalChannels
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization
open B22Continuation.MPSRawWitnessWhitening B22Continuation.MPSRawWitnessTauBounds
open B22Continuation.MPSCommonLimitEnergyOrder B22Continuation.MPSActualWordGramMixing
open B22Continuation.MPSActualCutMoments B22Continuation.MPSOpenAtLength
open B22Continuation.MPSActualBufferGeometry B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSWhiteningPullback B22Continuation.MPSTwoBufferWhitening
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSCanonicalState
open B22Continuation.MPSBufferGroundSupport
open B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem cast_openAt (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    {N M : ℕ} (e : N=M) (hN : 2≤N) : castMat e (openAt h N hN)=openAt h M (by omega) := by
  cases e
  rfl

/-- Actual manuscript rawTau and rawW, including every original length
and normalization. This is finite common-limit energy, not yet its GNS identity. -/
theorem raw_tau_finite_energy_upper (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) (a p : ℕ)
    (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)))
    (hzero : openAt h (s+(a+p)+1) (by omega)*C=0)
    (e : ℝ) (he : e<1)
    (hgram : (wordGram A (s+a-1)-(1-e) • ((1 : Matrix b b ℂ) ⊗ₖ rho)).PosSemidef) :
    let hdis : 2*(s+a)≤s+(a+p)+1 := by omega
    (rawTau A rho s a p hdis C*stateEnergyMatrix A rho h (p+1-(s+a))).trace.re≤
      2*rawW A s a p C/(1-e)^2 := by
  let ell := s+a
  let k := p+1-ell
  have hell : 2≤ell := by dsimp [ell]; omega
  have hEll : ell-1+1=ell := by omega
  have hN : ell+(k+ell)=s+(a+p)+1 := by dsimp [ell,k]; omega
  let hdis : 2*(s+a)≤s+(a+p)+1 := by omega
  let F := bufferFilter A s a p
  let sigmaRaw := F*normalizedDensity C*Fᴴ
  let sigma := castMat hN.symm sigmaRaw
  let U := oldU A rho ell k
  let X := rawX A rho s a p hdis C
  have hw := actual_raw_whitening A rho hrho s hs hspan a p hdis C hC
  change X.PosSemidef ∧ U*X*Uᴴ=sigma ∧ _ at hw
  have hb := finite_tau_energy_order A rho hrho h hh hff (ell-1) k
    (by omega) (by rw [hEll]; exact hspan ell (by dsimp [ell]; omega)) e he.le hgram X hw.1
  have htotal (N : ℕ) (hN0 : 2≤N) : openAt h N hN0=energy h N := by
    rw [energy,dif_pos hN0]
  rw [htotal,hEll,energy,dif_pos (by omega)] at hb
  change (1-e)^2*(rawTau A rho s a p hdis C*stateEnergyMatrix A rho h k).trace.re≤
    (U*X*Uᴴ*openAt h (ell+(k+ell)) (by omega)).trace.re at hb
  rw [hw.2.1] at hb
  have hp : (sigma*openAt h (ell+(k+ell)) (by omega)).trace=
      (sigmaRaw*openAt h (s+(a+p)+1) (by omega)).trace := by
    have hz := cast_openAt h hN.symm (by omega)
    change (castMat hN.symm sigmaRaw*openAt h (ell+(k+ell)) (by omega)).trace=_
    rw [← hz,← MPSBufferProjectionAlgebra.castMat_mul,castMat_trace]
  rw [hp] at hb
  have hm := (actual_first_second_moments A rho hrho h hh hup hff s a p (by omega) hsep C hC hzero).1
  have hF : Fᴴ=F := (actual_bufferFilter_projection A s a p hdis).1.eq
  change (F*normalizedDensity C*F*openAt h (s+(a+p)+1) (by omega)).trace.re≤2*rawW A s a p C at hm
  have hupper : (1-e)^2*(rawTau A rho s a p hdis C*stateEnergyMatrix A rho h k).trace.re≤
      2*rawW A s a p C := by
    dsimp only [sigmaRaw] at hb
    rw [hF] at hb
    exact hb.trans hm
  change (rawTau A rho s a p hdis C*stateEnergyMatrix A rho h k).trace.re≤_
  exact (le_div_iff₀ (sq_pos_of_pos (by linarith : 0<1-e))).mpr (by nlinarith [hupper])

/-- Model-derived eta is common to ALL original witnesses and volumes.
The only remaining GNS-energy step is a separate, explicit obligation. -/
theorem model_raw_tau_finite_energy_upper (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m, s-1≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ (∀ j,0≤eta j) ∧
      ∀ (a p : ℕ) (hsep : 2*(s+a)+2≤s+(a+p)+1)
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
        openAt h (s+(a+p)+1) (by omega)*C=0 → eta (s+a-1)<1 →
        (rawTau A rho s a p (by omega) C*stateEnergyMatrix A rho h (p+1-(s+a))).trace.re≤
          2*rawW A s a p C/(1-eta (s+a-1))^2 := by
  obtain ⟨d,lambda,hd,hd1,hl,hpl,hbounds,htend⟩ :=
    actual_word_gram_mixing A rho hrho ht hu hf (s-1) (by omega) (hspan _ le_rfl)
  let eta : ℕ → ℝ := fun j => (1+(Fintype.card b : ℝ)/lambda)*(1-d)^(j/(s-1))
  refine ⟨eta,htend,fun j => mul_nonneg (by positivity) (pow_nonneg (by linarith) _),?_⟩
  intro a p hsep C hC hzero he
  exact raw_tau_finite_energy_upper A rho hrho h hh hup hff s hs hspan a p hsep C hC hzero
    (eta (s+a-1)) he (hbounds (s+a-1)).1

#print axioms cast_openAt
#print axioms raw_tau_finite_energy_upper
#print axioms model_raw_tau_finite_energy_upper
end B22Continuation.MPSRawTauEnergyUpper
