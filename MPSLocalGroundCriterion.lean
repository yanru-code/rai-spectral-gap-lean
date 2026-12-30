import MPSGroundNullExpectation
import MPSGlobalBondIdentification

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace B22Continuation.MPSLocalGroundCriterion
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSGroundNullExpectation B22Continuation.MPSGlobalBondIdentification
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSActualOBCCompactLimit
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- Literal physical commutator, including the two interfaces around O. -/
def commutatorMatrix (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (O : LocalMat σ n) :
    LocalMat σ (n+1) := energy h ((n+1)+(n+1)+1)*centeredHom n O-
      centeredHom n O*energy h ((n+1)+(n+1)+1)

def localDerivationGraph (h : Matrix (Word σ 2) (Word σ 2) ℂ) :
    Set (QuasiLocal σ × QuasiLocal σ) :=
  {p | ∃ (n : ℕ) (O : LocalMat σ n),
    p=(localToGlobal n O,localToGlobal (n+1) (commutatorMatrix h n O))}

def LocalGround (q : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) : Prop :=
  ∀ (n : ℕ) (O : LocalMat σ n),
    0≤q.functional (star (localToGlobal n O)*localToGlobal (n+1) (commutatorMatrix h n O))

def ClosedGraphGround (q : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) : Prop :=
  ∀ p ∈ closure (localDerivationGraph h),0≤q.functional (star p.1*p.2)

theorem localGround_iff_closedGraphGround (q : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) : LocalGround q h ↔ ClosedGraphGround q h := by
  constructor
  · intro hg p hp
    have hc : IsClosed {z : QuasiLocal σ × QuasiLocal σ | 0≤q.functional (star z.1*z.2)} := by
      apply isClosed_le continuous_const
      exact q.functional.continuous.comp (continuous_fst.star.mul continuous_snd)
    have hs : localDerivationGraph h ⊆
        {z : QuasiLocal σ × QuasiLocal σ | 0≤q.functional (star z.1*z.2)} := by
      rintro _ ⟨n,O,rfl⟩
      exact hg n O
    exact (closure_minimal hs hc) hp
  · intro hg n O
    have hm : (localToGlobal n O,localToGlobal (n+1) (commutatorMatrix h n O))∈localDerivationGraph h :=
      ⟨n,O,rfl⟩
    exact hg (localToGlobal n O,localToGlobal (n+1) (commutatorMatrix h n O)) (subset_closure hm)

theorem local_positive_expectation (q : QuantumState σ) (n : ℕ) (H : LocalMat σ n)
    (hH : H.PosSemidef) : 0≤q.functional (localToGlobal n H) := by
  obtain ⟨Z,hZ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hH.nonneg
  rw [hZ,map_mul,map_star]
  exact q.positive _

theorem ff_is_localGround (q : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (hff : IsFF q h) : LocalGround q h := by
  intro n O
  let H := energy h ((n+1)+(n+1)+1)
  let A := centeredHom n O
  have hH : H.PosSemidef := energy_psd h hh _
  have hz := null_positive_local_right_product q (n+1) H hH
    (ff_global_energy_zero q h hff (n+1)) (star (localToGlobal (n+1) A)*localToGlobal (n+1) A)
  have hp := local_positive_expectation q (n+1) (Aᴴ*H*A) (hH.conjTranspose_mul_mul_same A)
  have ho : localToGlobal n O=localToGlobal (n+1) A := by
    have he := global_transition n (n+1) (Nat.le_succ n) O
    rw [transition_step n n le_rfl,transition_self] at he
    exact he.symm
  change 0≤q.functional (star (localToGlobal n O)*
    localToGlobal (n+1) (H*A-A*H))
  rw [ho,map_sub,mul_sub,map_mul,map_mul,map_sub]
  have hz' : q.functional (star (localToGlobal (n+1) A)*
      (localToGlobal (n+1) A*localToGlobal (n+1) H))=0 := by
    simpa only [mul_assoc] using hz
  rw [hz',sub_zero]
  rw [← map_star,← map_mul,← map_mul]
  simpa only [Matrix.star_eq_conjTranspose,Matrix.mul_assoc] using hp

set_option pp.fullNames true in
#print axioms localGround_iff_closedGraphGround
set_option pp.fullNames true in
#print axioms local_positive_expectation
set_option pp.fullNames true in
#print axioms ff_is_localGround
end B22Continuation.MPSLocalGroundCriterion
