import MPSSourceConjugation
import MPSPhysicalGNSPreparation
import MPSGlobalBondIdentification

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace B22Continuation.MPSSourceMatrixUnitFormula
open B22Continuation.MPSWordNesting B22Continuation.MPSSimilarityGauge
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSPhysicalGNSPreparation B22Continuation.MPSSourceConjugation
open B22Continuation.MPSGlobalBondIdentification
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b]

/-- Exact extension of the published matrix-unit formula to arbitrary local
matrices. Neither canonical-state equality nor support-FF is assumed. -/
theorem source_formula_all_matrices (q : QuantumState σ) (V : σ → Matrix b b ℂ)
    (L R : Matrix b b ℂ) (hL : L.IsHermitian) (hR : R.IsHermitian)
    (hf : ∀ (n : ℕ), 1≤n → ∀ (w v : Word σ n),
      q.functional (coreEmbedding n (Matrix.single w v 1))=
        (L*wordProduct V w*R*(wordProduct V v)ᴴ).trace)
    (n : ℕ) (hn : 1≤n) (O : Matrix (Word σ n) (Word σ n) ℂ) :
    q.functional (coreEmbedding n O)=
      (twoBoundaryDensity (fun i => conjugate (V i)) n (conjugate L) (conjugate R)*O).trace := by
  refine Matrix.induction_on' O ?_ ?_ ?_
  · simp
  · intro X Y hX hY
    simp only [map_add,Matrix.mul_add,Matrix.trace_add,hX,hY]
  · intro w v a
    have he : Matrix.single w v a=a • Matrix.single w v (1 : ℂ) := by simp
    rw [he,map_smul,map_smul,hf n hn,Matrix.mul_smul,Matrix.trace_smul]
    rw [Matrix.trace_mul_single,source_density_entry V L R hL hR n w v]
    simp

theorem ff_core_bond_zero (q : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hff : IsFF q h) :
    q.functional (coreEmbedding 2 h)=0 := by
  rw [coreEmbedding_apply]
  change q.functional (localToGlobal 2 (MPSZeroWitnessLocalFF.physicalWindow h 5 (by omega) ⟨1,by omega⟩))=0
  rw [placed_bond_eq_integer_bond h 2 (by omega)]
  exact hff _

set_option pp.fullNames true in
#print axioms source_formula_all_matrices
set_option pp.fullNames true in
#print axioms ff_core_bond_zero
end B22Continuation.MPSSourceMatrixUnitFormula
