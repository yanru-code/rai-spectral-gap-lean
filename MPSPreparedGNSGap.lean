import MPSGNSQuadraticGap
import MPSPhysicalGNSOverlap

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Topology
set_option maxHeartbeats 100000
set_option autoImplicit false
namespace B22Continuation.MPSPreparedGNSGap
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan B22Continuation.MPSCanonicalState
open B22Continuation.MPSCanonicalQuasilocalState B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSLocalExcitationPreparation B22Continuation.MPSPurificationNorms
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSPhysicalGNSOverlap
open B22Continuation.MPSGNSQuadraticGap B22Continuation.MPSActualGNSRepresentation
open B22Continuation.MPSLocalAlgebraicLimit B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSPeriodicLiminfGap B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSFixedPointFaithfulness
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype b] [DecidableEq b]

def preparedLocalMatrix (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ)
    (Z : Matrix (Word σ k) (b×b) ℂ) : LocalMat σ k :=
  placementHom k (k+1) ⟨k-k/2,by omega⟩ (prepareOperator (coefficient A rho k) Z)

/-- The SAME gamma controls every physical core length and every explicitly
prepared purification vector. No R-dependent excitation-gap premise. -/
theorem prepared_physical_GNS_gap (hc : 0<Fintype.card σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (hrho : rho.PosDef) (ht : rho.trace=1)
    (hf : dualTransfer A rho=rho) (hu : (∑ a, A a*(A a)ᴴ)=1)
    (hff : (h*localDensity A 2 rho).trace=0) (s : ℕ)
    (hspan : ∀ N, s≤N → wordSpan A N=⊤)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=canonicalState A rho hrho.posSemidef ht hf hu)
    (hl : (0 : EReal)<Filter.liminf (fun N => (periodicGap h N : EReal)) atTop) :
    ∃ gamma : ℝ, 0<gamma ∧ ∀ (k : ℕ), s≤k → ∀ Z : Matrix (Word σ k) (b×b) ℂ,
      gamma*(‖vectorize Z‖^2-‖⟪purification A rho k,vectorize Z⟫_ℂ‖^2)≤
        gnsLocalEnergy (canonicalState A rho hrho.posSemidef ht hf hu) h k (preparedLocalMatrix A rho k Z) := by
  let omega := canonicalState A rho hrho.posSemidef ht hf hu
  obtain ⟨gamma,hgamma,hg⟩ := gns_quadratic_form_gap hc omega h hh hunique hl A rho hrho ht hff s hspan
  refine ⟨gamma,hgamma,fun k hk Z => ?_⟩
  have hb := hg k (preparedLocalMatrix A rho k Z)
  have hcore : coreEmbedding k (prepareOperator (coefficient A rho k) Z)=
      localToGlobal k (preparedLocalMatrix A rho k Z) := rfl
  rw [← hcore] at hb
  have hn := prepared_gns_norm A rho hrho ht hf hu k (hspan k hk) Z
  have ho := prepared_gns_overlap A rho hrho ht hf hu k (hspan k hk) Z
  dsimp only at hn ho
  rw [hn,ho] at hb
  exact hb

#print axioms prepared_physical_GNS_gap
end B22Continuation.MPSPreparedGNSGap
