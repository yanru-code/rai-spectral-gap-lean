import MPSOriginalQuantitativeConvergence
import MPSPhysicalBufferAnnihilation

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawAuxiliaryGroundConstraint
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSCanonicalState B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSFixedPointFaithfulness B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSCanonicalDensity B22Continuation.MPSPhysicalBufferAnnihilation
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSZeroWitnessLocalFF B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPaddingTransport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem coboundary_density_trace (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hu : (∑ a,A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (n : ℕ) (Y : Matrix (Word σ n) (Word σ n) ℂ) :
    ((embedLeft Y-embedRight Y)*localDensity A (n+1) rho).trace=0 := by
  rw [Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_mul_comm (embedLeft Y),
    ← traceLeft_pairing,density_traceLeft A rho hf,
    Matrix.trace_mul_comm (embedRight Y),← traceRight_pairing,density_traceRight A rho hu,sub_self]

theorem cutoff_ground_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 4≤n) :
    cutoffJ h n hn*groundProjection A n=0 := by
  have hz := physical_local_ground_zero A rho hrho h hh hff n (by omega)
  unfold cutoffJ
  rw [Matrix.add_mul,Matrix.sum_mul]
  have hb := hz 0
  rw [Matrix.mul_assoc,hb,Matrix.mul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Matrix.add_mul,Matrix.mul_assoc,hz,Matrix.mul_zero,
    Matrix.mul_assoc,hb,Matrix.mul_zero,add_zero]

theorem raw_slack_ground_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (hu : (∑ a,A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hcert : (conservativeSlack h (n+1) (by omega) delta Y).PosSemidef) :
    conservativeSlack h (n+1) (by omega) delta Y*groundProjection A (n+1)=0 := by
  have hd : groundProjection A (n+1)*localDensity A (n+1) rho=localDensity A (n+1) rho := by
    have hz := excited_density_zero A rho (n+1)
    dsimp only [excitedProjection] at hz
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hz
    exact hz.symm
  have hj : (cutoffJ h (n+1) (by omega)*localDensity A (n+1) rho).trace=0 := by
    rw [← hd,← Matrix.mul_assoc,cutoff_ground_zero A rho hrho h hh hff,Matrix.zero_mul,Matrix.trace_zero]
  have hh0 : (physicalWindow h (n+1) (by omega) 0*localDensity A (n+1) rho).trace=0 := by
    rw [← hd,← Matrix.mul_assoc,physical_local_ground_zero A rho hrho h hh hff,
      Matrix.zero_mul,Matrix.trace_zero]
  have htr : (conservativeSlack h (n+1) (by omega) delta Y*localDensity A (n+1) rho).trace=0 := by
    have hc := coboundary_density_trace A rho hu hf n Y
    change ((cutoffJ h (n+1) (by omega)-(delta : ℂ) • physicalWindow h (n+1) (by omega) 0+
      (embedLeft Y-embedRight Y))*localDensity A (n+1) rho).trace=0
    rw [Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,Matrix.smul_mul,
      Matrix.trace_smul,hj,hh0,smul_zero,sub_self,zero_add,hc]
  apply annihilation_projection_product A (n+1)
  apply local_annihilation A (n+1) (virtualWeight rho) (virtualWeight_posDef rho hrho)
    (conservativeSlack h (n+1) (by omega) delta Y) hcert
  rwa [← localDensity_eq_gram]

theorem raw_coboundary_ground_zero (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef)
    (hu : (∑ a,A a*(A a)ᴴ)=1) (hf : dualTransfer A rho=rho)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : Matrix (Word σ n) (Word σ n) ℂ)
    (hcert : (conservativeSlack h (n+1) (by omega) delta Y).PosSemidef) :
    (embedLeft Y-embedRight Y)*groundProjection A (n+1)=0 := by
  have hz := raw_slack_ground_zero A rho hrho hu hf h hh hff n hn delta Y hcert
  change (cutoffJ h (n+1) (by omega)-(delta : ℂ) • physicalWindow h (n+1) (by omega) 0+
    (embedLeft Y-embedRight Y))*groundProjection A (n+1)=0 at hz
  simpa only [Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,cutoff_ground_zero A rho hrho h hh hff,
    physical_local_ground_zero A rho hrho h hh hff,smul_zero,zero_sub,neg_zero,zero_add] using hz

#print axioms coboundary_density_trace
#print axioms cutoff_ground_zero
#print axioms raw_slack_ground_zero
#print axioms raw_coboundary_ground_zero
end B22Continuation.MPSRawAuxiliaryGroundConstraint
