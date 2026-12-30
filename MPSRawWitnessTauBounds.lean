import MPSRawWitnessWhitening
import MPSTwoBufferMetricControl

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 160000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawWitnessTauBounds
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSPhysicalBeta B22Continuation.MPSBetaOptimization B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSFixedBufferBound B22Continuation.MPSRightBufferBound
open B22Continuation.MPSWhiteningPullback B22Continuation.MPSWeightedOrthogonality
open B22Continuation.MPSTwoBufferWhitening B22Continuation.MPSPhysicalConcatenation
open B22Continuation.MPSRawWitnessWhitening B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSTwoBufferMetricControl
open B22Continuation.MPSPaddingTransport B22Continuation.MPSCenteredMarginalChannels
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def rawX (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) :=
  let ell := s+a
  let k := p+1-ell
  let hN : ell+(k+ell)=s+(a+p)+1 := by omega
  pullback (oldU A rho ell k) (castMat hN.symm
    (bufferFilter A s a p*normalizedDensity C*(bufferFilter A s a p)ᴴ))

def rawTau (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) := tau (rawX A rho s a p hdis C)

def rawW (A : σ → Matrix b b ℂ) (s a p : ℕ)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) :=
  (normalizedDensity C*(leftBufferQ A s a p+rightBufferQ A s a p)).trace.re

def TauBounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) (eps : ℝ) : Prop :=
  (rawTau A rho s a p hdis C*chiProjector A rho (p+1-(s+a))).trace.re≤
    eps^2*(rawTau A rho s a p hdis C).trace.re ∧
  (1-rawW A s a p C)/(1+eps)≤(rawTau A rho s a p hdis C).trace.re

theorem raw_tau_bounds_of_single_metric (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) (a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)))
    (eta : ℝ) (he : eta≤1) (hn : ‖1-(actualU A rho (s+a))ᴴ*actualU A rho (s+a)‖≤eta) :
    TauBounds A rho s a p hdis C (2*eta+eta^2) := by
  let ell := s+a
  let k := p+1-ell
  have hN : ell+(k+ell)=s+(a+p)+1 := by dsimp [ell,k]; omega
  let sigma := castMat hN.symm (bufferFilter A s a p*normalizedDensity C*(bufferFilter A s a p)ᴴ)
  let U := oldU A rho ell k
  let X := pullback U sigma
  let eps := 2*eta+eta^2
  have hw := actual_raw_whitening A rho hrho s hs hspan a p hdis C hC
  change X.PosSemidef ∧ U*X*Uᴴ=sigma ∧ X*(Uᴴ*U)*coreK A rho k=0 ∧
    (tau X).PosSemidef ∧ (tau X).trace=X.trace at hw
  have he0 : 0≤eta := (norm_nonneg _).trans hn
  have heps : 0≤eps := by dsimp [eps]; positivity
  have hnorm : ‖1-Uᴴ*U‖≤eps := old_metric_norm A rho ell k eta he hn
  have ho := overlap_bound X (Uᴴ*U) (coreK A rho k) hw.1
    (Matrix.isHermitian_conjTranspose_mul_self U) (coreK_isometry A rho hrho.posSemidef ht hf k)
    hw.2.2.1 eps hnorm
  have hmass : 1-rawW A s a p C≤sigma.trace.re := by
    dsimp [sigma]
    rw [castMat_trace,(actual_bufferFilter_projection A s a p hdis).1.eq]
    exact actual_normalized_joint_mass A s a p hdis C hC
  have hup := (metric_order_of_norm (Uᴴ*U) (Matrix.isHermitian_conjTranspose_mul_self U) eps hnorm).2
  have hlo := pullback_trace_lower U sigma hw.1 hw.2.1 eps (rawW A s a p C) heps hup hmass
  change (tau X*chiProjector A rho k).trace.re≤eps^2*(tau X).trace.re ∧
    (1-rawW A s a p C)/(1+eps)≤(tau X).trace.re
  rw [tau_ground_overlap,tau_trace]
  exact ⟨ho,hlo⟩

/-- Both tau inequalities are derived for ALL original witnesses; the single-
block estimate is obtained from the already verified model mixing theorem. -/
theorem model_tau_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) :
    ∃ eta : ℕ → ℝ, Tendsto eta atTop (𝓝 0) ∧ (∀ j, 0≤eta j) ∧
      ∀ (a p : ℕ) (hdis : 2*(s+a)≤s+(a+p)+1)
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
        eta (s+a)≤1 → TauBounds A rho s a p hdis C (2*eta (s+a)+(eta (s+a))^2) := by
  obtain ⟨eta,htend,hnorm⟩ := actual_whitened_gram_mixing A rho hrho ht hu hf (s-1) (by omega) (hspan _ le_rfl)
  refine ⟨eta,htend,fun j => (norm_nonneg _).trans (hnorm j),?_⟩
  intro a p hdis C hC he
  exact raw_tau_bounds_of_single_metric A rho hrho ht hf s hs hspan a p hdis C hC (eta (s+a)) he (hnorm _)

/-- A single fixed buffer and epsilon<1 work for every later core/volume.
This is the manuscript's actual tau trace lower bound and ground-overlap bound. -/
theorem fixed_buffer_tau_bounds (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) :
    ∃ a : ℕ, ∃ eps : ℝ, 0≤eps ∧ eps<1 ∧
      ∀ (p : ℕ) (hdis : 2*(s+a)≤s+(a+p)+1)
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) → TauBounds A rho s a p hdis C eps := by
  obtain ⟨eta,htend,he0,hbounds⟩ := model_tau_bounds A rho hrho ht hf hu s hs hspan
  have hev := (tendsto_order.mp htend).2 (1/4) (by norm_num : (0:ℝ)<1/4)
  obtain ⟨L,hL⟩ := eventually_atTop.1 hev
  have hq : eta (s+L)<1/4 := hL _ (by omega)
  have heeta : 0≤eta (s+L) := he0 _
  have hsquare : (eta (s+L))^2≤(1/4:ℝ)^2 := by
    nlinarith [mul_nonneg heeta (sub_nonneg.mpr hq.le)]
  refine ⟨L,2*eta (s+L)+(eta (s+L))^2,by positivity,by nlinarith [he0 (s+L)],?_⟩
  intro p hdis C hC
  exact hbounds L p hdis C hC (by linarith)

#print axioms raw_tau_bounds_of_single_metric
#print axioms model_tau_bounds
#print axioms fixed_buffer_tau_bounds
end B22Continuation.MPSRawWitnessTauBounds
