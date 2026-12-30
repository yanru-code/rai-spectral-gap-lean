import MPSCenteredDensityCompactness

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSCenteredMarginalChannels
open B22Continuation.PSDTraceSupport B22Continuation.QFaceBoundaryBounds
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSDisjointPadding B22Continuation.MPSFiniteStateExtension
open B22Continuation.MPSCenteredDensityCompactness
variable {σ : Type*} [Fintype σ] [DecidableEq σ]


theorem traceLeft_psd {n : ℕ} {C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ}
    (hC : C.PosSemidef) : (traceLeft C).PosSemidef := by
  let T := C.submatrix (firstSplit n).symm (firstSplit n).symm
  have hp : (∑ a : σ, T.submatrix (fun i => (a,i)) (fun i => (a,i))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ (fun a _ => (hC.submatrix (firstSplit n).symm).submatrix (fun i => (a,i)))
  convert hp using 1
  ext i j
  simp [traceLeft,partialTraceLeft,T,Matrix.sum_apply]


theorem traceRight_psd {n : ℕ} {C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ}
    (hC : C.PosSemidef) : (traceRight C).PosSemidef :=
  partial_trace_right_psd (hC.submatrix (lastSplit n).symm)


theorem traceRight_trace {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    (traceRight C).trace=C.trace := by
  rw [traceRight,partial_trace_right_trace,trace_submatrix_equiv]


theorem traceLeft_trace {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :
    (traceLeft C).trace=C.trace := by
  have he : (partialTraceLeft (C.submatrix (firstSplit n).symm (firstSplit n).symm)).trace=
      (C.submatrix (firstSplit n).symm (firstSplit n).symm).trace := by
    simp only [partialTraceLeft,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
    exact Finset.sum_comm
  exact he.trans (trace_submatrix_equiv (firstSplit n).symm C)

theorem castMat_trace {c d : ℕ} (he : c=d) (C : Matrix (Word σ c) (Word σ c) ℂ) :
    (castMat he C).trace=C.trace := by cases he; rfl

theorem castMat_self {n : ℕ} (he : n=n) (C : Matrix (Word σ n) (Word σ n) ℂ) :
    castMat he C=C := by cases he; rfl

def centerLength (n : ℕ) : (n+n+1)+1+1=(n+1)+(n+1)+1 := by omega

def reduce (n : ℕ) (C : Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ) :
    Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ :=
  traceLeft (traceRight (castMat (centerLength n).symm C))

def extend (n : ℕ) (C : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ :=
  castMat (centerLength n) (extendRight (extendLeft C))


theorem reduce_psd_trace (n : ℕ)
    (C : Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ) (hC : C.PosSemidef) :
    (reduce n C).PosSemidef ∧ (reduce n C).trace=C.trace := by
  exact ⟨traceLeft_psd (traceRight_psd (castMat_psd _ hC)),by
    rw [reduce,traceLeft_trace,traceRight_trace,castMat_trace]⟩


theorem extend_psd_trace (hc : 0<Fintype.card σ) (n : ℕ)
    (C : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) (hC : C.PosSemidef) :
    (extend n C).PosSemidef ∧ (extend n C).trace=C.trace := by
  exact ⟨castMat_psd _ (extensions_psd _ (extensions_psd C hC).2).1,by
    rw [extend,castMat_trace,(extensions_preserve_trace hc _).1,(extensions_preserve_trace hc C).2]⟩


theorem reduce_extend (hc : 0<Fintype.card σ) (n : ℕ)
    (C : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) : reduce n (extend n C)=C := by
  unfold reduce extend
  rw [castMat_trans,castMat_self,(extension_marginals hc _).1,(extension_marginals hc C).2]

theorem castMat_pairing {c d : ℕ} (he : c=d)
    (C : Matrix (Word σ d) (Word σ d) ℂ) (B : Matrix (Word σ c) (Word σ c) ℂ) :
    (castMat he.symm C*B).trace=(C*castMat he B).trace := by cases he; rfl


theorem reduce_pairing (n : ℕ)
    (C : Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ)
    (B : LocalHermitian (σ:=σ) n) :
    (reduce n C*HermitianMatrix.toMatrix _ B).trace=
      (C*HermitianMatrix.toMatrix _ (centeredObservable n B)).trace := by
  rw [reduce,traceLeft_pairing,traceRight_pairing,← embed_commute,castMat_pairing,centeredObservable_matrix]

#print axioms traceLeft_psd
#print axioms traceRight_psd
#print axioms reduce_psd_trace
#print axioms extend_psd_trace
#print axioms reduce_extend
#print axioms reduce_pairing
end B22Continuation.MPSCenteredMarginalChannels
