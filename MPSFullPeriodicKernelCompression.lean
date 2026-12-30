import MPSKernelCompressionBound
import MPSUniformOBCObservable

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSFullPeriodicKernelCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSPeriodicOBCRestriction B22Continuation.MPSKernelCompressionBound
open B22Continuation.MPSUniformOBCObservable B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSBoundaryTensor B22Continuation.MPSLocalStarAlgebraEmbedding
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem observed_hermitian (N : ℕ) (hN : 1≤N) (n : ℕ)
    (B : LocalMat σ n) (hB : B.IsHermitian) : (observedInOBC N hN n B).IsHermitian := by
  unfold observedInOBC
  split_ifs with hn
  · have hT : (transition n (MPSParityCenteredOBC.radius N) hn B).IsHermitian := by
      change star (transition n _ hn B)=transition n _ hn B
      rw [← map_star,hB.isSelfAdjoint.star_eq]
    unfold centeredInOBC
    split_ifs
    · exact castMat_hermitian _ _ hT
    · exact castMat_hermitian _ _ (embedRight_hermitian hT)
  · exact Matrix.isHermitian_zero

/-- Full-kernel operator-norm compression, uniformly over all ground vectors.
The sole uniqueness assumption is the original uniqueness of all infinite FF states. -/
theorem full_kernel_compression_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    ∀ eps : ℝ, 0<eps → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      let P := periodicZeroProjection h N hN
      let O := observedInOBC N (by omega) n (HermitianMatrix.toMatrix _ B)
      let m := (omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re
      ‖P*O*P-m • P‖<eps := by
  intro eps heps
  obtain ⟨N0,hN0⟩ := uniform_local_expectation hc omega h hh hunique n B (eps/2) (by linarith)
  refine ⟨N0,fun N hlarge hN => ?_⟩
  dsimp only
  apply lt_of_le_of_lt (compression_norm_bound _ _ (energy h N)
    (periodicZeroProjection_hermitian h N hN) (periodicZeroProjection_idempotent h N hN)
    (full_periodic_kernel_is_obc_zero h hh N hN _ (periodic_H_zeroProjection h N hN))
    (observed_hermitian N (by omega) n _ (HermitianMatrix.toMatrix_isHermitian _ B))
    _ (eps/2) (by linarith) ?_) (by linarith)
  intro C hC ht hz
  have hb := hN0 N hlarge (by omega) C hC ht hz
  simpa only [Real.dist_eq] using hb.le

def compressionNorm (omega : QuantumState σ)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (B : LocalHermitian (σ:=σ) n) (N : ℕ) : ℝ :=
  if hN : 2≤N then
    let P := periodicZeroProjection h N hN
    let O := observedInOBC N (by omega) n (HermitianMatrix.toMatrix _ B)
    ‖P*O*P-(omega.functional (localToGlobal n (HermitianMatrix.toMatrix _ B))).re • P‖
  else 0

theorem full_kernel_compression_tendsto (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (n : ℕ) (B : LocalHermitian (σ:=σ) n) :
    Tendsto (compressionNorm omega h n B) atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨N0,hN0⟩ := full_kernel_compression_uniform hc omega h hh hunique n B eps heps
  refine ⟨max N0 2,fun N hN => ?_⟩
  have h2 : 2≤N := le_trans (le_max_right _ _) hN
  rw [compressionNorm,dif_pos h2,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  exact hN0 N (le_trans (le_max_left _ _) hN) h2

#print axioms observed_hermitian
#print axioms full_kernel_compression_uniform
#print axioms full_kernel_compression_tendsto
end B22Continuation.MPSFullPeriodicKernelCompression
