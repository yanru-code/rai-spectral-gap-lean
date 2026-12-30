import MPSBufferWeightLimit

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSUniformCentralDefect
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSCanonicalState B22Continuation.MPSFixedPointFaithfulness
open B22Continuation.MPSQuasilocalFFUniqueness B22Continuation.MPSCentralDefectConvergence
open B22Continuation.MPSOBCMarginalFF
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

/-- Uniform over ALL normalized OBC zero states in all sufficiently large
volumes, not merely one chosen subsequence or one family of witnesses. -/
theorem central_Qs_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hr : rho.PosSemidef) (ht : rho.trace=1) (hf : dualTransfer A rho=rho)
    (hu : (∑ a, A a*(A a)ᴴ)=1) (hff : (h*localDensity A 2 rho).trace=0)
    (s : ℕ) (hs : 2≤s) :
    ∀ eps : ℝ, 0<eps → ∃ R0 : ℕ, ∀ R : ℕ, R0≤R → ∀ hRs : s≤R,
      ∀ C : Matrix (Word σ R) (Word σ R) ℂ,
      C.PosSemidef → C.trace=1 → energy h R*C=0 →
      (C*centralBlock (excitedProjection A s) R hRs).trace.re<eps := by
  intro eps heps
  by_contra hbad
  push_neg at hbad
  choose R hR hRs C hC htr hz haway using hbad
  have hdiv : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have hd := central_Qs_defect_tendsto_zero hc omega h hh hunique A rho hr ht hf hu hff
    s hs R hRs hdiv C hC htr hz
  have hev := (tendsto_order.mp hd).2 eps heps
  obtain ⟨j,hj⟩ := hev.exists
  exact (not_lt_of_ge (haway j)) hj

#print axioms central_Qs_uniform
end B22Continuation.MPSUniformCentralDefect
