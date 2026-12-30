import MPSActualOBCLocalConvergence

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 90000
set_option autoImplicit false
namespace B22Continuation.MPSUniformOBCObservable
open B22Continuation.MPSWordNesting B22Continuation.MPSCanonicalState
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSCenteredDensityCompactness
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Uniform over all volumes and all normalized OBC zero states.
The hypothesis is the original uniqueness of ALL bi-infinite FF states. -/
theorem uniform_local_expectation (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (n : ℕ) (O : LocalHermitian (σ:=σ) n) :
    ∀ eps : ℝ, 0<eps → ∃ R0 : ℕ, ∀ R : ℕ, R0≤R → ∀ hR : 1≤R,
      ∀ C : Matrix (Word σ R) (Word σ R) ℂ,
      C.PosSemidef → C.trace=1 → energy h R*C=0 →
      dist (C*observedInOBC R hR n (HermitianMatrix.toMatrix _ O)).trace.re
        (omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ O))).re<eps := by
  intro eps heps
  by_contra hbad
  push_neg at hbad
  choose R hR hpos C hC htr hz haway using hbad
  have hdiv : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have hd := actual_obc_local_expectations_tendsto hc omega h hh hunique R hpos hdiv C hC htr hz n O
  obtain ⟨j,hj⟩ := (Metric.tendsto_atTop.mp hd) eps heps
  exact (not_lt_of_ge (haway j)) (hj j le_rfl)

#print axioms uniform_local_expectation
end B22Continuation.MPSUniformOBCObservable
