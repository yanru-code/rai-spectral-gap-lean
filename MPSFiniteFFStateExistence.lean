import MPSGroundNullExpectation
import MPSActualOBCCompactLimit
import MPSPeriodicGroundStateLimits

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSFiniteFFStateExistence
open B22Continuation.MPSWordNesting B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSActualOBCCompactLimit B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPeriodicGroundStateLimits B22Continuation.MPSNormalizedBuffer
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem density_from_zero_vector (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (R : ℕ) (v : Word σ R → ℂ) (hv : v≠0) (hz : energy h R*ᵥv=0) :
    ∃ C : Matrix (Word σ R) (Word σ R) ℂ,
      C.PosSemidef ∧ C.trace=1 ∧ energy h R*C=0 := by
  have hp := Matrix.posSemidef_vecMulVec_self_star v
  have hn := normalized_psd_trace (pureMatrix v) hp (pureMatrix_nonzero v hv)
  refine ⟨normalizedDensity (pureMatrix v),hn.1,hn.2,?_⟩
  have he : energy h R*pureMatrix v=0 := by
    rw [pureMatrix,Matrix.mul_vecMulVec,hz]
    ext i j;simp
  simp only [normalizedDensity,Matrix.mul_smul,he,smul_zero]

/-- The original finite FF condition produces a genuine global FF state;
its existence is NOT added as a new assumption. -/
theorem global_ff_from_finite_zero_vectors (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef)
    (hff : ∀ R : ℕ,1≤R → ∃ v : Word σ R → ℂ,v≠0 ∧ energy h R*ᵥv=0) :
    ∃ q : QuantumState σ,IsFF q h := by
  have hd : ∀ j : ℕ,∃ C : Matrix (Word σ (j+1)) (Word σ (j+1)) ℂ,
      C.PosSemidef ∧ C.trace=1 ∧ energy h (j+1)*C=0 := by
    intro j
    obtain ⟨v,hv,hz⟩ := hff (j+1) (by omega)
    exact density_from_zero_vector h (j+1) v hv hz
  choose C hC ht hz using hd
  have hdiv : Tendsto (fun j : ℕ => j+1) atTop atTop :=
    tendsto_add_atTop_nat 1
  obtain ⟨F,phi,hphi,hlim,hcomp,hFF⟩ := actual_obc_compatible_FF_limit
    Fintype.card_pos h hh (fun j => j+1) (fun _ => by omega) hdiv C hC ht hz
  exact ⟨fromFamily F hcomp,fromFamily_FF F hcomp h hh hFF⟩

set_option pp.fullNames true in
#print axioms density_from_zero_vector
set_option pp.fullNames true in
#print axioms global_ff_from_finite_zero_vectors
end B22Continuation.MPSFiniteFFStateExistence
