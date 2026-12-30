import MPSLocalGroundCriterion

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 60000
namespace B22Continuation.MPSPhysicalDerivationPlacement
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.MPSLocalGroundCriterion
open B22Continuation.MPSLocalEnergyCommutator B22Continuation.MPSGlobalBondIdentification
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The graph's second coordinate is the ACTUAL physical commutator at every
larger volume, including both interface bonds. -/
theorem commutator_global_independent_of_volume
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n r : ℕ) (hn : n+1≤r) (O : LocalMat σ n) :
    localToGlobal r (energy h (r+r+1)*transition n r (by omega) O-
      transition n r (by omega) O*energy h (r+r+1))=
      localToGlobal (n+1) (commutatorMatrix h n O) := by
  have he := open_commutator_localization h n r hn O
  dsimp only at he
  rw [he]
  have ht : transition n r (by omega) O=transition (n+1) r hn (centeredHom n O) := by
    have hc := congrArg (fun f => f O) (transition_trans n (n+1) r (Nat.le_succ n) hn)
    rw [transition_step n n le_rfl,transition_self] at hc
    exact hc.symm
  rw [ht,← map_mul,← map_mul,← map_sub]
  exact global_transition (n+1) r hn (commutatorMatrix h n O)

set_option pp.fullNames true in
#print axioms commutator_global_independent_of_volume
end B22Continuation.MPSPhysicalDerivationPlacement
