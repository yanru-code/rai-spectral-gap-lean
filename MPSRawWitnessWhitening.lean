import MPSRawBufferReparametrization
import MPSActualOuterTrace

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 150000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawWitnessWhitening
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPaddingTransport B22Continuation.MPSBufferProjectionAlgebra
open B22Continuation.MPSRawBufferReparametrization B22Continuation.MPSPhysicalFilteredPullback
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSNormalizedBuffer B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSGroundProjection B22Continuation.MPSCanonicalWhitening
open B22Continuation.MPSWhitenedGroundProjection B22Continuation.MPSWhiteningPullback
open B22Continuation.MPSTwoBufferWhitening B22Continuation.MPSPhysicalConcatenation
open B22Continuation.MPSActualOuterTrace
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem castMat_inverse {n m : ℕ} (h : n=m) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    castMat h.symm (castMat h B)=B := by cases h; rfl

theorem castMat_star {n m : ℕ} (h : n=m) (B : Matrix (Word σ n) (Word σ n) ℂ) :
    castMat h Bᴴ=(castMat h B)ᴴ := by cases h; rfl

theorem castMat_ground (A : σ → Matrix b b ℂ) {n m : ℕ} (h : n=m) :
    castMat h (groundProjection A n)=groundProjection A m := by cases h; rfl

def Witness (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) : Prop :=
    let ell := s+a
    let k := p+1-ell
    let hN : ell+(k+ell)=s+(a+p)+1 := by omega
    let sigmaRaw := bufferFilter A s a p*normalizedDensity C*(bufferFilter A s a p)ᴴ
    let sigma := castMat hN.symm sigmaRaw
    let U := oldU A rho ell k
    let X := pullback U sigma
    X.PosSemidef ∧ U*X*Uᴴ=sigma ∧ X*(Uᴴ*U)*coreK A rho k=0 ∧
      (tau X).PosSemidef ∧ (tau X).trace=X.trace

/-- Exact original feasible-witness instance. All length equalities, filtering
support and metric orthogonality are derived, rather than supplied as assumptions. -/
theorem actual_raw_whitening (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) (a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ MPSBetaOptimization.rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    Witness A rho s a p hdis C := by
  let ell := s+a
  let k := p+1-ell
  have hN : ell+(k+ell)=s+(a+p)+1 := by dsimp [ell,k]; omega
  let sigmaRaw := bufferFilter A s a p*normalizedDensity C*(bufferFilter A s a p)ᴴ
  let sigma := castMat hN.symm sigmaRaw
  let U := oldU A rho ell k
  let X := pullback U sigma
  change X.PosSemidef ∧ U*X*Uᴴ=sigma ∧ X*(Uᴴ*U)*coreK A rho k=0 ∧
    (tau X).PosSemidef ∧ (tau X).trace=X.trace
  have hraw := filtered_witness_ground_orthogonal A s hs hspan a p C hC
  have hsigPSD : sigma.PosSemidef := castMat_psd hN.symm hraw.1
  have hz : sigma*groundProjection A (ell+(k+ell))=0 := by
    have hh := congrArg (castMat hN.symm) hraw.2
    simpa only [sigma,sigmaRaw,castMat_mul,castMat_ground,castMat_zero] using hh
  have hF : castMat hN (endFilter A ell k)=bufferFilter A s a p :=
    actual_filter_reparametrization A s a p hdis
  have hFb : castMat hN.symm (bufferFilter A s a p)=endFilter A ell k := by
    rw [← hF,castMat_inverse]
  have hsig : sigma=filtered A ell k (castMat hN.symm (normalizedDensity C)) := by
    dsimp [sigma,sigmaRaw]
    rw [castMat_mul,castMat_mul,castMat_star,hFb]
    rfl
  have hsp : wordSpan A ell=⊤ := hspan ell (by dsimp [ell]; omega)
  have hinj := actual_oldU_injective A rho hrho ell k hsp
  have hsupp : (U*leftInverse U)*sigma=sigma := by
    rw [hsig]
    exact actual_filtered_support A rho hrho ell k hsp _
  have hrec := pullback_reconstruct U sigma hsigPSD hsupp
  have hspN : wordSpan A (ell+(k+ell))=⊤ := hspan _ (by dsimp [ell]; omega)
  have hPU : groundProjection A (ell+(k+ell))*actualU A rho (ell+(k+ell))=
      actualU A rho (ell+(k+ell)) := by
    rw [← actualU_projector A rho hrho _ hspN,Matrix.mul_assoc,
      leftInverse_mul _ (actualU_injective A rho hrho _ hspN),Matrix.mul_one]
  have hzero : sigma*U*coreK A rho k=0 := by
    rw [Matrix.mul_assoc,physical_concatenation A rho hrho]
    calc
      _ = sigma*(groundProjection A (ell+(k+ell))*actualU A rho (ell+(k+ell))) := by rw [hPU]
      _ = 0 := by rw [← Matrix.mul_assoc,hz,Matrix.zero_mul]
  exact ⟨hrec.1,hrec.2,pullback_metric_orthogonality U sigma hinj hrec.2 _ hzero,
    tau_psd X hrec.1,tau_trace X⟩


/-- The original RawZero alternative supplies the witness; no metric equations,
support or density-family uniqueness assumptions are introduced. -/
theorem actual_rawzero_witness (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m, s-1≤m → wordSpan A m=⊤) (a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hzero : RawZero A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))
      (actualH h hh (s+(a+p)) (by omega))) :
    ∃ C ∈ MPSBetaOptimization.rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)),
      (MPSOpenAtLength.openAt h (s+(a+p)+1) (by omega))*C=0 ∧ Witness A rho s a p hdis C := by
  obtain ⟨C,hC,hHC⟩ := hzero
  exact ⟨C,hC,hHC,actual_raw_whitening A rho hrho s hs hspan a p hdis C hC⟩

#print axioms castMat_inverse
#print axioms castMat_star
#print axioms castMat_ground
#print axioms actual_raw_whitening
#print axioms actual_rawzero_witness
end B22Continuation.MPSRawWitnessWhitening
