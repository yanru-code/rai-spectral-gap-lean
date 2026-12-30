
import MPSCanonicalKernel
import QICLean.Algebra.Matrix.MatrixAux

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 300000
namespace B22Continuation.MPSFaithfulDensity
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSCanonicalKernel
open B22Continuation.QFaceBoundaryBounds

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Faithfulness is derived from a positive-definite virtual weight, not assumed
as an annihilation or physical-kernel hypothesis. No injectivity of Phi is needed. -/
theorem annihilates_of_weighted_trace_zero (Phi : Matrix ι κ ℂ)
    (W : Matrix κ κ ℂ) (hW : W.PosDef) (h : Matrix ι ι ℂ) (hh : h.PosSemidef)
    (hff : (h * (Phi * W * Phiᴴ)).trace = 0) : h * Phi = 0 := by
  have hM : (Phiᴴ * h * Phi).PosSemidef := hh.conjTranspose_mul_mul_same Phi
  have htr : (W * (Phiᴴ * h * Phi)).trace = 0 := by
    calc
      _ = ((W * Phiᴴ) * (h * Phi)).trace := by simp only [Matrix.mul_assoc]
      _ = ((h * Phi) * (W * Phiᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (h * (Phi * W * Phiᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = 0 := hff
  have hz := Matrix.posSemidef_eq_zero_of_posDef_trace_mul_eq_zero hM hW htr
  obtain ⟨Y,hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.nonneg
  have hy : h = Yᴴ * Y := by simpa only [Matrix.star_eq_conjTranspose] using hY
  have hgram : (Y * Phi)ᴴ * (Y * Phi) = 0 := by
    simpa only [Matrix.conjTranspose_mul,← Matrix.mul_assoc,hy] using hz
  have hyphi : Y * Phi = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp hgram
  rw [hy,Matrix.mul_assoc,hyphi,Matrix.mul_zero]

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- Literal matrix of the trace-word boundary map, with vectorized boundary
indices (i,j). This fixes the transpose/conjugation convention explicitly. -/
def boundaryMatrix (A : σ → Matrix b b ℂ) (n : ℕ) : Matrix (Word σ n) (b × b) ℂ :=
  fun w ij => wordProduct A w ij.2 ij.1

theorem boundaryMatrix_mulVec (A : σ → Matrix b b ℂ) (n : ℕ) (B : Matrix b b ℂ) :
    boundaryMatrix A n *ᵥ (fun ij => B ij.1 ij.2) = (boundaryMap A n B).ofLp := by
  funext w
  change (boundaryMatrix A n *ᵥ (fun ij => B ij.1 ij.2)) w = (B * wordProduct A w).trace
  simp only [Matrix.mulVec,dotProduct,boundaryMatrix,
    Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,mul_comm]

def density (A : σ → Matrix b b ℂ) (n : ℕ) (W : Matrix (b × b) (b × b) ℂ) :=
  boundaryMatrix A n * W * (boundaryMatrix A n)ᴴ

theorem density_psd (A : σ → Matrix b b ℂ) (n : ℕ)
    {W : Matrix (b × b) (b × b) ℂ} (hW : W.PosSemidef) : (density A n W).PosSemidef :=
  hW.mul_mul_conjTranspose_same (boundaryMatrix A n)

theorem local_annihilation (A : σ → Matrix b b ℂ) (n : ℕ)
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (h : Matrix (Word σ n) (Word σ n) ℂ) (hh : h.PosSemidef)
    (hff : (h * density A n W).trace = 0) :
    ∀ v ∈ groundSpace A n, h *ᵥ v.ofLp = 0 := by
  have hz := annihilates_of_weighted_trace_zero (boundaryMatrix A n) W hW h hh hff
  rintro v ⟨B,rfl⟩
  rw [← boundaryMatrix_mulVec,Matrix.mulVec_mulVec,hz,Matrix.zero_mulVec]

theorem open_annihilation (A : σ → Matrix b b ℂ) (s : ℕ)
    (h : Matrix (Word σ s) (Word σ s) ℂ)
    (hlocal : ∀ v ∈ groundSpace A s, h *ᵥ v.ofLp = 0) :
    ∀ k (v : EuclideanSpace ℂ (Word σ (s+k))), v ∈ groundSpace A (s+k) →
      openHamiltonian h k *ᵥ v.ofLp = 0 := by
  intro k
  induction k with
  | zero => simpa [openHamiltonian,window] using hlocal
  | succ k ih =>
    intro v hv
    have hright : ∀ k (u : EuclideanSpace ℂ (Word σ (s+k))), u ∈ groundSpace A (s+k) →
        rightPad h k *ᵥ u.ofLp = 0 := by
      intro k
      induction k with
      | zero => exact hlocal
      | succ j hj =>
        intro u hu
        apply (embedRight_kernel_iff _ _).mpr
        intro a
        exact hj (rightSlice a u) (right_nesting A (s+j) hu a)
    rw [openHamiltonian_succ,Matrix.add_mulVec,hright (k+1) v hv,zero_add]
    apply (embedLeft_kernel_iff _ _).mpr
    intro a
    exact ih (leftSlice a v) (left_nesting A (s+k) hv a)

theorem open_on_face_of_ff_density (A : σ → Matrix b b ℂ) (s k : ℕ)
    (W : Matrix (b × b) (b × b) ℂ) (hW : W.PosDef)
    (h : Matrix (Word σ s) (Word σ s) ℂ) (hh : h.PosSemidef)
    (hff : (h * density A s W).trace = 0) :
    openHamiltonian h k = excitedProjection A (s+k) * openHamiltonian h k * excitedProjection A (s+k) := by
  have hp := annihilation_projection_product A (s+k) (openHamiltonian h k)
    (open_annihilation A s h (local_annihilation A s W hW h hh hff) k)
  apply supported_constraint_on_face (openHamiltonian_psd hh k).isHermitian
    (excitedProjection_hermitian A (s+k))
  simpa only [excitedProjection,sub_sub_cancel] using hp

#print axioms annihilates_of_weighted_trace_zero
#print axioms boundaryMatrix_mulVec
#print axioms density_psd
#print axioms local_annihilation
#print axioms open_annihilation
#print axioms open_on_face_of_ff_density
end B22Continuation.MPSFaithfulDensity
