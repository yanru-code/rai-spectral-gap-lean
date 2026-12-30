import MPSLocalGroundCriterion
import MPSFiniteFFStateExistence

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 60000
namespace B22Continuation.MPSGroundUniquenessTransfer
open B22Continuation.MPSWordNesting B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSLocalGroundCriterion B22Continuation.MPSFiniteFFStateExistence
open B22Continuation.MPSOBCMarginalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem unique_local_ground_implies_ff_unique (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hfin : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0)
    (hu : ∀ q : QuantumState σ,LocalGround q h → q=omega) :
    IsFF omega h ∧ ∀ q : QuantumState σ,IsFF q h → q=omega := by
  obtain ⟨q,hq⟩ := global_ff_from_finite_zero_vectors h hh hfin
  have he : q=omega := hu q (ff_is_localGround q h hh hq)
  refine ⟨?_,fun q hq => hu q (ff_is_localGround q h hh hq)⟩
  rwa [← he]

theorem unique_closed_graph_ground_implies_ff_unique (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hfin : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0)
    (hu : ∀ q : QuantumState σ,ClosedGraphGround q h → q=omega) :
    IsFF omega h ∧ ∀ q : QuantumState σ,IsFF q h → q=omega := by
  apply unique_local_ground_implies_ff_unique omega h hh hfin
  intro q hq
  exact hu q ((localGround_iff_closedGraphGround q h).mp hq)

set_option pp.fullNames true in
#print axioms unique_local_ground_implies_ff_unique
set_option pp.fullNames true in
#print axioms unique_closed_graph_ground_implies_ff_unique
end B22Continuation.MPSGroundUniquenessTransfer
