import MPSRawZeroStateALimit

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSCenteredDensityCompactness
open B22Continuation.MPSOBCDensityFamily B22Continuation.MPSStationaryExists
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def algebraEmbed (n : ℕ) (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ :=
  castMat (centerLength n) (embedLeft (embedRight B))

def localEvaluation (F : DensityFamily (σ:=σ)) (n : ℕ) :
    Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ →ₗ[ℂ] ℂ where
  toFun B := (matrix (F n)*B).trace
  map_add' B C := by rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c B := by rw [Matrix.mul_smul,Matrix.trace_smul]; rfl

theorem evaluation_one (F : DensityFamily (σ:=σ)) (n : ℕ) : localEvaluation F n 1=1 := by
  change (matrix (F n)*1).trace=1
  rw [Matrix.mul_one,(matrix_properties (F n)).2]

theorem evaluation_positive (F : DensityFamily (σ:=σ)) (n : ℕ)
    (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) (hB : B.PosSemidef) :
    0 ≤ localEvaluation F n B := (matrix_properties (F n)).1.trace_mul_nonneg hB

theorem reduce_complex_pairing (n : ℕ)
    (C : Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ)
    (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    (reduce n C*B).trace=(C*algebraEmbed n B).trace := by
  unfold algebraEmbed
  rw [reduce,traceLeft_pairing,traceRight_pairing,← embed_commute,castMat_pairing (centerLength n)]

theorem compatible_exact_marginal (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) (n : ℕ) :
    reduce n (matrix (F (n+1)))=matrix (F n) := by
  let D : LocalHermitian (σ:=σ) n := HermitianMatrix.ofMatrix _ (reduce n (matrix (F (n+1))))
    (reduce_psd_trace n _ (matrix_properties (F (n+1))).1).1.isHermitian
  have hall : ∀ B : LocalHermitian (σ:=σ) n, inner ℝ B D=inner ℝ B (F n).val := by
    intro B
    calc
      _ = (reduce n (matrix (F (n+1)))*HermitianMatrix.toMatrix _ B).trace.re := by
        rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]; rfl
      _ = (matrix (F (n+1))*HermitianMatrix.toMatrix _ (centeredObservable n B)).trace.re :=
        congrArg Complex.re (reduce_pairing n _ B)
      _ = inner ℝ (centeredObservable n B) (F (n+1)).val := by
        rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]; rfl
      _ = _ := hF n B
  have he : D=(F n).val := by
    have hh := hall (D-(F n).val)
    have hz : inner ℝ (D-(F n).val) (D-(F n).val)=0 := by
      rw [inner_sub_right,hh,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  have hm := congrArg (HermitianMatrix.toMatrix _) he
  simpa only [D,HermitianMatrix.toMatrix_ofMatrix,matrix] using hm

/-- Full complex observables, not just Hermitian test matrices. -/
theorem evaluation_compatible (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) (n : ℕ)
    (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    localEvaluation F (n+1) (algebraEmbed n B)=localEvaluation F n B := by
  change (matrix (F (n+1))*algebraEmbed n B).trace=(matrix (F n)*B).trace
  rw [← reduce_complex_pairing,compatible_exact_marginal F hF n]

theorem evaluation_conjTranspose (F : DensityFamily (σ:=σ)) (n : ℕ)
    (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    localEvaluation F n Bᴴ=star (localEvaluation F n B) := by
  change (matrix (F n)*Bᴴ).trace=star (matrix (F n)*B).trace
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,(matrix_properties (F n)).1.isHermitian.eq,
    Matrix.trace_mul_comm]

#print axioms evaluation_one
#print axioms evaluation_positive
#print axioms reduce_complex_pairing
#print axioms compatible_exact_marginal
#print axioms evaluation_compatible
#print axioms evaluation_conjTranspose
end B22Continuation.MPSLocalStateFunctionals
