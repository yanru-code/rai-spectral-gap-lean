import MPSMixedPreparedEnergy
import MPSRawTauEnergyUpper

noncomputable section
open Matrix Filter SemidefiniteProgram
open scoped ComplexOrder MatrixOrder Kronecker InnerProductSpace Topology
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualGNSEnergyBounds
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSMixedPreparedEnergy B22Continuation.MPSPreparedGNSGap
open B22Continuation.MPSGNSQuadraticGap B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSCommonLimitEnergyOrder
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSRawWitnessTauBounds B22Continuation.MPSRawWitnessWhitening
open B22Continuation.MPSRawTauEnergyUpper B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSActualOuterTrace
open B22Continuation.MPSOpenAtLength
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def rawGNSEnergy (omega : QuantumState σ) (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (s a p : ℕ)
    (hdis : 2*(s+a)≤s+(a+p)+1)
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ) : ℝ :=
  ∑ j : Word σ (p+1-(s+a))×(b×b),
    gnsLocalEnergy omega h (p+1-(s+a))
      (preparedLocalMatrix A rho (p+1-(s+a)) (sqrtColumnFamily (rawTau A rho s a p hdis C) j))

theorem actual_raw_GNS_energy_eq_finite (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (a p : ℕ) (hdis : 2*(s+a)≤s+(a+p)+1) (hcore : s-1≤p+1-(s+a))
    (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ)
    (hC : C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega))) :
    rawGNSEnergy (canonicalState A rho hrho.posSemidef ht hf hu) A rho h s a p hdis C=
      (rawTau A rho s a p hdis C*stateEnergyMatrix A rho h (p+1-(s+a))).trace.re := by
  have hw := actual_raw_whitening A rho hrho s hs hspan a p hdis C hC
  exact mixed_GNS_energy_formula A rho hrho ht hu hf h hh hff _ (hspan _ hcore) _ hw.2.2.2.1

/-- Original RawZero construction's SAME GNS energy, with a model-derived
overlap error and one gamma chosen before all a,p,C. -/
theorem model_raw_GNS_energy_lower (hc : 0<Fintype.card σ)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (hunique : ∀ q : QuantumState σ,IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ,0<gamma ∧ ∃ eta : ℕ → ℝ,Tendsto eta atTop (𝓝 0) ∧ (∀ j,0≤eta j) ∧
      ∀ (a p : ℕ) (hdis : 2*(s+a)≤s+(a+p)+1) (hcore : s-1≤p+1-(s+a))
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) → eta (s+a)≤1 →
        TauBounds A rho s a p hdis C (2*eta (s+a)+(eta (s+a))^2) ∧
        gamma*(1-(2*eta (s+a)+(eta (s+a))^2)^2)*(rawTau A rho s a p hdis C).trace.re≤
          rawGNSEnergy (canonicalState A rho hrho.posSemidef ht hf hu) A rho h s a p hdis C := by
  obtain ⟨gamma,hgamma,hgap⟩ := model_mixed_energy_gap hc A rho hrho ht hu hf h hh hff (s-1) hspan hunique hl
  obtain ⟨eta,htend,hpos,hbounds⟩ := model_tau_bounds A rho hrho ht hf hu s hs hspan
  refine ⟨gamma,hgamma,eta,htend,hpos,?_⟩
  intro a p hdis hcore C hC he
  refine ⟨hbounds a p hdis C hC he,?_⟩
  rw [actual_raw_GNS_energy_eq_finite A rho hrho ht hu hf h hh hff s hs hspan a p hdis hcore C hC]
  have hw := actual_raw_whitening A rho hrho s hs hspan a p hdis C hC
  have hg := hgap (p+1-(s+a)) hcore (rawTau A rho s a p hdis C) hw.2.2.2.1
  have ho := (hbounds a p hdis C hC he).1
  have hm := mul_le_mul_of_nonneg_left ho hgamma.le
  nlinarith [hm]

theorem model_raw_GNS_energy_upper (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (s : ℕ) (hs : 2≤s)
    (hspan : ∀ m,s-1≤m → wordSpan A m=⊤)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) :
    ∃ eta : ℕ → ℝ,Tendsto eta atTop (𝓝 0) ∧ (∀ j,0≤eta j) ∧
      ∀ (a p : ℕ) (hsep : 2*(s+a)+2≤s+(a+p)+1) (hcore : s-1≤p+1-(s+a))
        (C : Matrix (Word σ (s+(a+p)+1)) (Word σ (s+(a+p)+1)) ℂ),
        C ∈ rawFeasible A (s+(a+p)) (actualG A s (s+(a+p)) (by omega)) →
        openAt h (s+(a+p)+1) (by omega)*C=0 → eta (s+a-1)<1 →
        rawGNSEnergy (canonicalState A rho hrho.posSemidef ht hf hu) A rho h s a p (by omega) C≤
          2*rawW A s a p C/(1-eta (s+a-1))^2 := by
  obtain ⟨eta,htend,hpos,hbounds⟩ := model_raw_tau_finite_energy_upper A rho hrho ht hu hf s hs hspan h hh hup hff
  refine ⟨eta,htend,hpos,?_⟩
  intro a p hsep hcore C hC hz he
  rw [actual_raw_GNS_energy_eq_finite A rho hrho ht hu hf h hh hff s hs hspan a p (by omega) hcore C hC]
  exact hbounds a p hsep C hC hz he

#print axioms actual_raw_GNS_energy_eq_finite
#print axioms model_raw_GNS_energy_lower
#print axioms model_raw_GNS_energy_upper
end B22Continuation.MPSActualGNSEnergyBounds
