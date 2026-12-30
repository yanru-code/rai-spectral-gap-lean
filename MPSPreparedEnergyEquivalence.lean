import MPSEmittedCoefficient
import MPSGNSCoreEnergy

noncomputable section
open Matrix
open scoped Kronecker ComplexOrder MatrixOrder
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSPreparedEnergyEquivalence
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSEndpointEmission B22Continuation.MPSCoreEmissionEnergy
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
open B22Continuation.MPSEmittedCoefficient B22Continuation.MPSPhysicalCoreWindow
open B22Continuation.MPSActualInterfaceCompression B22Continuation.MPSCommonLimitEnergyOrder
open B22Continuation.MPSFiniteChoiAmplification B22Continuation.MPSCommonLimitIdentification
open B22Continuation.MPSGNSCoreEnergy B22Continuation.MPSGNSQuadraticGap
open B22Continuation.MPSPreparedGNSGap B22Continuation.MPSCanonicalQuasilocalState
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSLocalParent B22Continuation.MPSOpenAtLength B22Continuation.MPSWordSpan
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

theorem actual_emission_amplify (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (k : ℕ) :
    amplify (emissionChannel (endpointEmission A rho)) (effectiveInput h k)=stateEnergyMatrix A rho h k := by
  ext ⟨w,u⟩ ⟨v,z⟩
  exact congrArg (fun M : Matrix (b×b) (b×b) ℂ => M u z)
    (emissionChannel_placedDouble A rho hrho
      ((effectiveInput h k).submatrix (fun s => (w,s)) (fun t => (v,t))))

theorem rectangular_reindexed_energy {p q v : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [Fintype v] [DecidableEq v]
    (T : Matrix p v ℂ) (H : Matrix p p ℂ) (e : q≃p) :
    (T*Tᴴ*H).trace=(T.submatrix e id*(T.submatrix e id)ᴴ*H.submatrix e e).trace := by
  have hg : (T*Tᴴ).submatrix e e=T.submatrix e id*(T.submatrix e id)ᴴ := by
    rw [Matrix.submatrix_mul T Tᴴ e id e Function.bijective_id]
    rfl
  calc
    _ = ((T*Tᴴ*H).submatrix e e).trace := (trace_submatrix_equiv e _).symm
    _ = ((T*Tᴴ).submatrix e e*H.submatrix e e).trace := by
      rw [Matrix.submatrix_mul (T*Tᴴ) H e e e e.bijective]
    _ = _ := by rw [hg]

/-- Exact complex finite identity: the SAME h_infty,k as in the verified
rawTau upper bound, including full rho, physical word order and virtual swap. -/
theorem finite_prepared_energy (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (k : ℕ) (hspan : wordSpan A k=⊤)
    (Z : Matrix (Word σ k) (b×b) ℂ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) :
    let B := window (prepareOperator (coefficient A rho k) Z) 2 (1 : Fin 3)
    (localDensity A (k+2) rho*(Bᴴ*openAt h (k+2) (by omega)*B)).trace=
      (pureMatrix Z*stateEnergyMatrix A rho h k).trace := by
  let B := window (prepareOperator (coefficient A rho k) Z) 2 (1 : Fin 3)
  let C := coefficient A rho (k+2)
  let H := openAt h (k+2) (by omega)
  have hC : C*Cᴴ=localDensity A (k+2) rho := coefficient_reduced_density A rho hrho.posSemidef (k+2)
  have hp := emitted_prepared A rho hrho k hspan Z
  change emitted (endpointEmission A rho) Z=(B*C).submatrix (effectiveWordOrder k).symm id at hp
  change (localDensity A (k+2) rho*(Bᴴ*H*B)).trace=_
  calc
    _ = ((B*C)*(B*C)ᴴ*H).trace := by
      rw [← hC,Matrix.conjTranspose_mul]
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (C*Cᴴ*Bᴴ*H) B
    _ = (emitted (endpointEmission A rho) Z*(emitted (endpointEmission A rho) Z)ᴴ*effectiveInput h k).trace := by
      have he := rectangular_reindexed_energy (B*C) H (effectiveWordOrder k).symm
      rw [← hp] at he
      exact he
    _ = (pureMatrix Z*amplify (emissionChannel (endpointEmission A rho)) (effectiveInput h k)).trace :=
      emitted_energy_trace _ Z _
    _ = _ := by rw [actual_emission_amplify A rho hrho h k]

/-- The actual prepared GNS energy and the finite common-limit energy
are equal, not merely separately bounded. -/
theorem prepared_GNS_energy_eq_common (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (ht : rho.trace=1) (hu : (∑ a,A a*(A a)ᴴ)=1)
    (hf : dualTransfer A rho=rho) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : (h*localDensity A 2 rho).trace=0)
    (k : ℕ) (hspan : wordSpan A k=⊤) (Z : Matrix (Word σ k) (b×b) ℂ) :
    gnsLocalEnergy (canonicalState A rho hrho.posSemidef ht hf hu) h k (preparedLocalMatrix A rho k Z)=
      (pureMatrix Z*stateEnergyMatrix A rho h k).trace.re := by
  rw [preparedLocalMatrix,gns_core_energy A rho hrho ht hu hf h hh hff]
  exact congrArg Complex.re (finite_prepared_energy A rho hrho k hspan Z h)

#print axioms actual_emission_amplify
#print axioms rectangular_reindexed_energy
#print axioms finite_prepared_energy
#print axioms prepared_GNS_energy_eq_common
end B22Continuation.MPSPreparedEnergyEquivalence
