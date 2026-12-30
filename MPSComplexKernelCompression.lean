import MPSFullPeriodicKernelCompression
import MPSActualGNSRepresentation

noncomputable section
open Matrix SemidefiniteProgram Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology InnerProductSpace
set_option maxHeartbeats 140000
set_option autoImplicit false
namespace B22Continuation.MPSComplexKernelCompression
open B22Continuation.MPSWordNesting B22Continuation.MPSPeriodicPhysicalOperator
open B22Continuation.MPSFullPeriodicKernelCompression B22Continuation.MPSQuasilocalFFUniqueness
open B22Continuation.MPSQuasilocalCompletion B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSActualOBCLocalConvergence B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSActualGNSRepresentation B22Continuation.MPSParityCenteredOBC
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

theorem functional_star (omega : QuantumState σ) (a : QuasiLocal σ) :
    star (omega.functional a)=omega.functional (star a) := by
  rw [← omega_overlap]
  change (starRingEnd ℂ) ⟪stateVector omega 1,stateVector omega a⟫_ℂ=omega.functional (star a)
  rw [inner_conj_symm,stateVector_inner,mul_one]

theorem functional_hermitian (omega : QuantumState σ) (n : ℕ)
    (O : LocalMat σ n) (hO : O.IsHermitian) :
    omega.functional (localToGlobal n O)=((omega.functional (localToGlobal n O)).re : ℂ) := by
  have hs : star (localToGlobal n O)=localToGlobal n O := by
    rw [← map_star,hO.isSelfAdjoint.star_eq]
  have hreal : IsSelfAdjoint (omega.functional (localToGlobal n O)) :=
    isSelfAdjoint_iff.mpr ((functional_star omega _).trans (congrArg omega.functional hs))
  have him := congrArg Complex.im hreal.star_eq
  simp only [Complex.star_def,Complex.conj_im] at him
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im]; linarith

def observedLinear (N : ℕ) (hN : 1≤N) (n : ℕ) :
    LocalMat σ n →ₗ[ℂ] Matrix (Word σ N) (Word σ N) ℂ :=
  if hn : n≤radius N then
    if ho : N=radius N+radius N+1 then
      (castHom ho.symm).toLinearMap.comp (transition n (radius N) hn).toLinearMap
    else
      (castHom (show (radius N+radius N+1)+1=N by
        rcases radius_parity N hN with he | he
        · exact False.elim (ho he)
        · omega)).toLinearMap.comp
          ((rightHom _).toLinearMap.comp (transition n (radius N) hn).toLinearMap)
  else 0

theorem observedLinear_apply (N : ℕ) (hN : 1≤N) (n : ℕ) (O : LocalMat σ n) :
    observedLinear N hN n O=observedInOBC N hN n O := by
  unfold observedLinear observedInOBC
  split_ifs with hn ho
  · change castHom ho.symm _=_
    rw [castHom_apply,centeredInOBC,dif_pos ho]
    rfl
  · change castHom _ (rightHom _ _)=_
    rw [castHom_apply,centeredInOBC,dif_neg ho]
    rfl
  · rfl

def defectMap (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ)
    (N : ℕ) (hN : 2≤N) (n : ℕ) :
    LocalMat σ n →ₗ[ℂ] Matrix (Word σ N) (Word σ N) ℂ where
  toFun O := periodicZeroProjection h N hN * observedLinear N (by omega) n O * periodicZeroProjection h N hN
    - omega.functional (localToGlobal n O) • periodicZeroProjection h N hN
  map_add' O V := by simp only [map_add,Matrix.mul_add,Matrix.add_mul,add_smul]; abel
  map_smul' c O := by simp only [map_smul,Matrix.mul_smul,Matrix.smul_mul,smul_sub,smul_smul]; rfl

def realMatrix {i : Type*} (O : Matrix i i ℂ) := (1/2 : ℂ) • (O+Oᴴ)
def imagMatrix {i : Type*} (O : Matrix i i ℂ) := (-Complex.I/2 : ℂ) • (O-Oᴴ)

theorem realMatrix_hermitian {i : Type*} (O : Matrix i i ℂ) : (realMatrix O).IsHermitian := by
  change (realMatrix O)ᴴ=realMatrix O
  simp [realMatrix,Matrix.conjTranspose_smul,add_comm]

theorem imagMatrix_hermitian {i : Type*} (O : Matrix i i ℂ) : (imagMatrix O).IsHermitian := by
  change (imagMatrix O)ᴴ=imagMatrix O
  simp only [imagMatrix,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose]
  ext i j
  simp [Matrix.smul_apply,Matrix.sub_apply]
  ring

theorem matrix_decomposition {i : Type*} (O : Matrix i i ℂ) :
    O=realMatrix O+Complex.I • imagMatrix O := by
  ext i j
  simp [realMatrix,imagMatrix,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem hermitian_defect_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (n : ℕ) (O : LocalMat σ n) (hO : O.IsHermitian) :
    ∀ eps : ℝ, 0<eps → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ‖defectMap omega h N hN n O‖<eps := by
  let B : LocalHermitian (σ:=σ) n := HermitianMatrix.ofMatrix _ O hO
  have hB : HermitianMatrix.toMatrix _ B=O := HermitianMatrix.toMatrix_ofMatrix _ _ _
  intro eps heps
  obtain ⟨N0,hN0⟩ := full_kernel_compression_uniform hc omega h hh hunique n B eps heps
  refine ⟨N0,fun N hlarge hN => ?_⟩
  have hb := hN0 N hlarge hN
  dsimp only at hb
  rw [hB] at hb
  change ‖periodicZeroProjection h N hN * observedLinear N (by omega) n O * periodicZeroProjection h N hN
    - omega.functional (localToGlobal n O) • periodicZeroProjection h N hN‖<eps
  rw [observedLinear_apply,functional_hermitian omega n O hO,Complex.coe_smul]
  exact hb

/-- Arbitrary complex local observables, full kernel and exact complex omega(O).
No periodic ground-state uniqueness is used. -/
theorem complex_full_kernel_compression_uniform (hc : 0<Fintype.card σ)
    (omega : QuantumState σ) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hunique : ∀ q : QuantumState σ, IsFF q h → q=omega)
    (n : ℕ) (O : LocalMat σ n) :
    ∀ eps : ℝ, 0<eps → ∃ N0 : ℕ, ∀ N : ℕ, N0≤N → ∀ hN : 2≤N,
      ‖defectMap omega h N hN n O‖<eps := by
  intro eps heps
  obtain ⟨Nr,hr⟩ := hermitian_defect_uniform hc omega h hh hunique n (realMatrix O)
    (realMatrix_hermitian O) (eps/2) (by linarith)
  obtain ⟨Ni,hi⟩ := hermitian_defect_uniform hc omega h hh hunique n (imagMatrix O)
    (imagMatrix_hermitian O) (eps/2) (by linarith)
  refine ⟨max Nr Ni,fun N hlarge hN => ?_⟩
  have hrN := hr N (le_trans (le_max_left _ _) hlarge) hN
  have hiN := hi N (le_trans (le_max_right _ _) hlarge) hN
  have he := congrArg (defectMap omega h N hN n) (matrix_decomposition O)
  rw [map_add,map_smul] at he
  rw [he]
  calc
    _ ≤ ‖defectMap omega h N hN n (realMatrix O)‖+
        ‖Complex.I • defectMap omega h N hN n (imagMatrix O)‖ := norm_add_le _ _
    _ = ‖defectMap omega h N hN n (realMatrix O)‖+
        ‖defectMap omega h N hN n (imagMatrix O)‖ := by simp only [norm_smul,Complex.norm_I,one_mul]
    _ < eps := by linarith

#print axioms functional_star
#print axioms functional_hermitian
#print axioms observedLinear_apply
#print axioms realMatrix_hermitian
#print axioms imagMatrix_hermitian
#print axioms matrix_decomposition
#print axioms hermitian_defect_uniform
#print axioms complex_full_kernel_compression_uniform

end B22Continuation.MPSComplexKernelCompression
