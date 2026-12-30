import MPSCompatibleFiniteTower

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 450000
set_option autoImplicit false
namespace B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSWordNesting B22Continuation.MPSCenteredDensityCompactness
open B22Continuation.MPSCenteredMarginalChannels B22Continuation.MPSStationaryExists
open B22Continuation.MPSCompatibleFiniteTower B22Continuation.QFaceIsometry
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def matrix {n : ℕ} (x : DensityState (σ:=σ) n) := HermitianMatrix.toMatrix _ x.val

theorem matrix_properties {n : ℕ} (x : DensityState (σ:=σ) n) :
    (matrix x).PosSemidef ∧ (matrix x).trace=1 := by
  have hp : (matrix x).PosSemidef := x.property.1
  have ht : (matrix x).trace.re=1 := (traceH_eq x.val).symm.trans x.property.2
  refine ⟨hp,?_⟩
  apply Complex.ext
  · exact ht
  · exact (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm

def ofMatrix (n : ℕ) (C : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ)
    (hC : C.PosSemidef) (ht : C.trace=1) : DensityState (σ:=σ) n :=
  ⟨HermitianMatrix.ofMatrix _ C hC.isHermitian,by
    constructor
    · change (HermitianMatrix.toMatrix _ (HermitianMatrix.ofMatrix _ C hC.isHermitian)).PosSemidef
      rwa [HermitianMatrix.toMatrix_ofMatrix]
    · rw [traceH_eq,HermitianMatrix.toMatrix_ofMatrix,ht]; rfl⟩

theorem matrix_ofMatrix (n : ℕ) (C : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ)
    (hC : C.PosSemidef) (ht : C.trace=1) : matrix (ofMatrix n C hC ht)=C :=
  HermitianMatrix.toMatrix_ofMatrix _ C hC.isHermitian

def down (n : ℕ) (x : DensityState (σ:=σ) (n+1)) : DensityState (σ:=σ) n :=
  ofMatrix n (reduce n (matrix x)) (reduce_psd_trace n _ (matrix_properties x).1).1
    ((reduce_psd_trace n _ (matrix_properties x).1).2.trans (matrix_properties x).2)

def up (hc : 0<Fintype.card σ) (n : ℕ) (x : DensityState (σ:=σ) n) : DensityState (σ:=σ) (n+1) :=
  ofMatrix (n+1) (extend n (matrix x)) (extend_psd_trace hc n _ (matrix_properties x).1).1
    ((extend_psd_trace hc n _ (matrix_properties x).1).2.trans (matrix_properties x).2)

theorem down_matrix (n : ℕ) (x : DensityState (σ:=σ) (n+1)) : matrix (down n x)=reduce n (matrix x) := by
  simp only [down,matrix,ofMatrix,HermitianMatrix.toMatrix_ofMatrix]
theorem up_matrix (hc : 0<Fintype.card σ) (n : ℕ) (x : DensityState (σ:=σ) n) :
    matrix (up hc n x)=extend n (matrix x) := by
  simp only [up,matrix,ofMatrix,HermitianMatrix.toMatrix_ofMatrix]

theorem down_up (hc : 0<Fintype.card σ) (n : ℕ) (x : DensityState (σ:=σ) n) : down n (up hc n x)=x := by
  apply Subtype.ext
  apply hermitian_ext
  change matrix (down n (up hc n x))=matrix x
  rw [down_matrix,up_matrix,reduce_extend hc]

def obcFamily (hc : 0<Fintype.card σ) (N : ℕ) (x : DensityState (σ:=σ) N) : DensityFamily (σ:=σ) :=
  fromFinite down (up hc) N x

theorem obcFamily_top (hc : 0<Fintype.card σ) (N : ℕ) (x : DensityState (σ:=σ) N) :
    obcFamily hc N x N=x := fromFinite_top down (up hc) N x

theorem obcFamily_marginals (hc : 0<Fintype.card σ) (N : ℕ) (x : DensityState (σ:=σ) N) (n : ℕ) :
    reduce n (matrix (obcFamily hc N x (n+1)))=matrix (obcFamily hc N x n) := by
  have hh := congrArg matrix (fromFinite_consistent down (up hc) (down_up hc) N x n)
  rwa [down_matrix] at hh

theorem obcFamily_compatible (hc : 0<Fintype.card σ) (N : ℕ) (x : DensityState (σ:=σ) N) :
    CenteredCompatible (obcFamily hc N x) := by
  intro n B
  calc
    _ = (matrix (obcFamily hc N x (n+1))*HermitianMatrix.toMatrix _ (centeredObservable n B)).trace.re := by
      rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]; rfl
    _ = (reduce n (matrix (obcFamily hc N x (n+1)))*HermitianMatrix.toMatrix _ B).trace.re :=
      (congrArg Complex.re (reduce_pairing n _ B)).symm
    _ = (matrix (obcFamily hc N x n)*HermitianMatrix.toMatrix _ B).trace.re := by rw [obcFamily_marginals]
    _ = _ := by rw [HermitianMatrix.inner_eq_re_trace_mul,Matrix.trace_mul_comm]; rfl

/-- An actual finite density, not an assumed compatible family, is the input. -/
theorem actual_finite_density_compatible (hc : 0<Fintype.card σ) (N : ℕ)
    (C : Matrix (Word σ (N+N+1)) (Word σ (N+N+1)) ℂ) (hC : C.PosSemidef) (ht : C.trace=1) :
    let F := obcFamily hc N (ofMatrix N C hC ht)
    CenteredCompatible F ∧ matrix (F N)=C := by
  exact ⟨obcFamily_compatible hc N _,by rw [obcFamily_top,matrix_ofMatrix]⟩

#print axioms matrix_properties
#print axioms down_up
#print axioms obcFamily_top
#print axioms obcFamily_marginals
#print axioms obcFamily_compatible
#print axioms actual_finite_density_compatible
end B22Continuation.MPSOBCDensityFamily
