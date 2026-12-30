import MPSPeriodicGroundExistence
import MPSComplexKernelCompression
import MPSFullKernelSpectralGap

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 150000
set_option autoImplicit false
namespace B22Continuation.MPSPeriodicGroundStateLimits
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSPeriodicPhysicalOperator B22Continuation.MPSPeriodicMPSZeroState
open B22Continuation.MPSPeriodicGroundExistence B22Continuation.MPSFullKernelSpectralGap
open B22Continuation.MPSComplexKernelCompression B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSCanonicalState B22Continuation.MPSLocalStateOperatorBound
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSActualOBCLocalConvergence
variable {i : Type*} [Fintype i] [DecidableEq i]

def pureMatrix (v : i → ℂ) := Matrix.vecMulVec v (star v)

theorem pureMatrix_nonzero (v : i → ℂ) (hv : v≠0) : pureMatrix v≠0 := by
  intro hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have he := congrFun (congrFun hz j) j
  change v j*star (v j)=0 at he
  exact mul_ne_zero hj (star_ne_zero.mpr hj) he

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def periodicDensity (A : σ → Matrix b b ℂ) (N : ℕ) :=
  normalizedDensity (pureMatrix (periodicMPS A N).ofLp)

theorem periodicDensity_properties (A : σ → Matrix b b ℂ)
    (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (N : ℕ) (hN : 2≤N)
    (hs : wordSpan A N=⊤) :
    (periodicDensity A N).PosSemidef ∧ (periodicDensity A N).trace=1 ∧
      periodicHamiltonian h N hN*periodicDensity A N=0 := by
  have hv : (periodicMPS A N).ofLp≠0 := by
    intro hz
    apply periodicMPS_nonzero A rho ht N hs
    apply PiLp.ext
    intro j
    exact congrFun hz j
  have hD := Matrix.posSemidef_vecMulVec_self_star (periodicMPS A N).ofLp
  have hn := normalized_psd_trace _ hD (pureMatrix_nonzero _ hv)
  refine ⟨hn.1,hn.2,?_⟩
  have hz : periodicHamiltonian h N hN*pureMatrix (periodicMPS A N).ofLp=0 := by
    rw [pureMatrix,Matrix.mul_vecMulVec,periodicMPS_zero_energy A rho hrho h hh hff N hN]
    ext j k
    simp
  simpa only [periodicDensity,normalizedDensity,Matrix.mul_smul,hz,smul_zero]

variable [Nonempty σ]

theorem full_kernel_density_fixed (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (C : Matrix (Word σ N) (Word σ N) ℂ)
    (hC : C.IsHermitian) (hz : periodicHamiltonian h N hN*C=0) :
    periodicZeroProjection h N hN*C=C ∧ C*periodicZeroProjection h N hN=C := by
  have hleft : periodicZeroProjection h N hN*C=C := by
    ext j k
    have hv : periodicHamiltonian h N hN*ᵥ(fun l => C l k)=0 := by
      funext l
      exact congrFun (congrFun hz l) k
    exact congrFun (periodicZeroProjection_fixes h N hN (fun l => C l k) hv) j
  refine ⟨hleft,?_⟩
  simpa only [Matrix.conjTranspose_mul,(periodicZeroProjection_hermitian h N hN).eq,hC.eq] using
    congrArg Matrix.conjTranspose hleft

theorem ground_expectation_error_bound (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (N : ℕ) (hN : 2≤N)
    (C : Matrix (Word σ N) (Word σ N) ℂ) (hC : C.PosSemidef) (ht : C.trace=1)
    (hz : periodicHamiltonian h N hN*C=0) (n : ℕ) (O : LocalMat σ n) :
    ‖(C*observedInOBC N (by omega) n O).trace-omega.functional (localToGlobal n O)‖≤
      ‖defectMap omega h N hN n O‖ := by
  obtain ⟨hPC,hCP⟩ := full_kernel_density_fixed h N hN C hC.isHermitian hz
  have he : (C*defectMap omega h N hN n O).trace=
      (C*observedInOBC N (by omega) n O).trace-omega.functional (localToGlobal n O) := by
    change (C*(periodicZeroProjection h N hN*observedLinear N (by omega) n O*periodicZeroProjection h N hN
      - omega.functional (localToGlobal n O) • periodicZeroProjection h N hN)).trace=_
    rw [Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,hCP,ht,smul_eq_mul,mul_one]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hCP,Matrix.trace_mul_cycle,hPC,observedLinear_apply]
  rw [← he]
  exact density_trace_operator_bound C _ hC ht

/-- Uniform local limits of ALL periodic ground densities, including the
normalized actual periodic MPS. No rank-one replacement of the full kernel. -/
theorem periodic_ground_expectations_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega) (n : ℕ) (O : LocalMat σ n) :
    ∀ eps : ℝ, 0<eps → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ∀ C : Matrix (Word σ N) (Word σ N) ℂ, C.PosSemidef → C.trace=1 →
        periodicHamiltonian h N hN*C=0 →
      ‖(C*observedInOBC N (by omega) n O).trace-omega.functional (localToGlobal n O)‖<eps := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := complex_full_kernel_compression_uniform hc omega h hh hunique n O eps heps
  refine ⟨N0,fun N hlarge hN C hC ht hz => ?_⟩
  exact (ground_expectation_error_bound omega h N hN C hC ht hz n O).trans_lt (hN0 N hlarge hN)

#print axioms pureMatrix_nonzero
#print axioms periodicDensity_properties
#print axioms full_kernel_density_fixed
#print axioms ground_expectation_error_bound
#print axioms periodic_ground_expectations_uniform
end B22Continuation.MPSPeriodicGroundStateLimits
