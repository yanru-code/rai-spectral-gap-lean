import MPSBufferProjectionAlgebra

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 400000
set_option autoImplicit false
namespace B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.PSDTraceSupport B22Continuation.MPSWordNesting
open B22Continuation.MPSGroundProjection B22Continuation.MPSLocalParent
open B22Continuation.MPSCanonicalKernel B22Continuation.MPSPaddingTransport
open B22Continuation.MPSOpenAtLength B22Continuation.MPSPhysicalBeta
open B22Continuation.MPSBetaOptimization B22Continuation.MPSNormalizedBuffer
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

theorem psd_sum_zero_product (B : ι → Matrix κ κ ℂ) (hB : ∀ i, (B i).PosSemidef)
    (C : Matrix κ κ ℂ) (hz : (∑ i, B i)*C=0) : ∀ i, B i*C=0 := by
  intro i
  ext j k
  have hv : (∑ i, B i)*ᵥ (fun l => C l k)=0 := by
    funext j
    exact congrFun (congrFun hz j) k
  have hi := (psd_sum_kernel_iff B hB (fun l => C l k)).mp hv i
  exact congrFun hi j

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Every physical nearest-neighbour window once, in the literal length-R space. -/
def physicalWindow (h : Matrix (Word σ 2) (Word σ 2) ℂ) (R : ℕ) (hR : 2 ≤ R)
    (i : Fin (R-2+1)) : Matrix (Word σ R) (Word σ R) ℂ :=
  castMat (show 2+(R-2)=R by omega) (window h (R-2) i)

theorem openAt_window_sum (h : Matrix (Word σ 2) (Word σ 2) ℂ) (R : ℕ) (hR : 2 ≤ R) :
    openAt h R hR=∑ i : Fin (R-2+1), physicalWindow h R hR i := by
  change castMat (show 2+(R-2)=R by omega) (openHamiltonian h (R-2))= _
  rw [openHamiltonian,castMat_sum]
  rfl

theorem physicalWindow_psd (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (R : ℕ) (hR : 2 ≤ R) (i : Fin (R-2+1)) :
    (physicalWindow h R hR i).PosSemidef := castMat_psd _ (window_psd hh (R-2) i)

/-- Zero energy of the normalized witness implies every literal physical local
term vanishes on its range, without any OBC kernel-matching assumption. -/
theorem normalized_zero_physical_terms (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (hh : h.PosSemidef) (R : ℕ) (hR : 2 ≤ R)
    (C : Matrix (Word σ R) (Word σ R) ℂ) (hz : openAt h R hR*C=0) :
    ∀ i, physicalWindow h R hR i*normalizedDensity C=0 := by
  have hn : openAt h R hR*normalizedDensity C=0 := by
    simp only [normalizedDensity,Matrix.mul_smul,hz,smul_zero]
  rw [openAt_window_sum] at hn
  exact psd_sum_zero_product _ (physicalWindow_psd h hh R hR) _ hn

/-- Instantiates the beta=0 branch with its actual physical local constraints.
This does not assert existence of a zero branch at any length. -/
theorem rawZero_normalized_local_ff (A : σ → Matrix b b ℂ) (s n : ℕ)
    (hR : s ≤ n+1) (h2R : 2 ≤ n+1)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hzero : RawZero A n (actualG A s n hR) (actualH h hh n h2R)) :
    ∃ C ∈ rawFeasible A n (actualG A s n hR),
      (normalizedDensity C).PosSemidef ∧ (normalizedDensity C).trace=1 ∧
      normalizedDensity C=excitedProjection A (n+1)*normalizedDensity C*excitedProjection A (n+1) ∧
      ∀ i, physicalWindow h (n+1) h2R i*normalizedDensity C=0 := by
  obtain ⟨C,hC,hHC⟩ := hzero
  have ht := raw_trace_positive A n _ C hC
  have hn := normalized_psd_trace C hC.1 (fun hz => by simpa [hz] using ht)
  refine ⟨C,hC,hn.1,hn.2,normalization_face C _ hC.2.1,?_⟩
  apply normalized_zero_physical_terms h hh (n+1) h2R C
  simpa only [actualH,HermitianMatrix.toMatrix_ofMatrix] using hHC

#print axioms psd_sum_zero_product
#print axioms openAt_window_sum
#print axioms physicalWindow_psd
#print axioms normalized_zero_physical_terms
#print axioms rawZero_normalized_local_ff
end B22Continuation.MPSZeroWitnessLocalFF
