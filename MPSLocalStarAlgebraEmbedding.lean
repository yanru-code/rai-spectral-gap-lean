import MPSLocalStateOperatorBound
import Mathlib.Analysis.CStarAlgebra.Hom

noncomputable section
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 500000
set_option autoImplicit false
namespace B22Continuation.MPSLocalStarAlgebraEmbedding
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSPaddingTransport B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSBufferProjectionAlgebra B22Continuation.MPSPhysicalCutDecomposition
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def leftHom (n : ℕ) :
    Matrix (Word σ n) (Word σ n) ℂ →⋆ₐ[ℂ] Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ where
  toFun := embedLeft
  map_zero' := by simp [embedLeft]
  map_add' B C := by simp [embedLeft,Matrix.kronecker_add,Matrix.submatrix_add]
  map_one' := embedLeft_one n
  map_mul' := embedLeft_mul
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one,embedLeft,Matrix.kronecker_smul,
      Matrix.submatrix_smul,Matrix.submatrix_one_equiv]
  map_star' B := by simp [embedLeft,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

def rightHom (n : ℕ) :
    Matrix (Word σ n) (Word σ n) ℂ →⋆ₐ[ℂ] Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ where
  toFun := embedRight
  map_zero' := by simp [embedRight]
  map_add' B C := by simp [embedRight,Matrix.add_kronecker,Matrix.submatrix_add]
  map_one' := embedRight_one n
  map_mul' := embedRight_mul
  commutes' c := by
    simp [Algebra.algebraMap_eq_smul_one,embedRight,Matrix.smul_kronecker,
      Matrix.submatrix_smul,Matrix.submatrix_one_equiv]
  map_star' B := by simp [embedRight,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_kronecker]

def castHom {a b : ℕ} (h : a=b) :
    Matrix (Word σ a) (Word σ a) ℂ →⋆ₐ[ℂ] Matrix (Word σ b) (Word σ b) ℂ := by
  cases h
  exact StarAlgHom.id ℂ _

def centeredHom (n : ℕ) :
    Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ →⋆ₐ[ℂ]
      Matrix (Word σ ((n+1)+(n+1)+1)) (Word σ ((n+1)+(n+1)+1)) ℂ :=
  (castHom (MPSCenteredMarginalChannels.centerLength n)).comp
    ((leftHom _).comp (rightHom _))

theorem castHom_apply {a b : ℕ} (h : a=b)
    (B : Matrix (Word σ a) (Word σ a) ℂ) : castHom h B=castMat h B := by
  cases h; rfl

theorem centeredHom_apply (n : ℕ) (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) :
    centeredHom n B=algebraEmbed n B := by
  change castHom _ _= _
  rw [castHom_apply]; rfl

theorem leftHom_injective [Nonempty σ] (n : ℕ) : Function.Injective (leftHom (σ:=σ) n) := by
  intro B C h
  let a : σ := Classical.choice inferInstance
  ext i j
  have he := congrArg (fun X => X (Fin.cons a i) (Fin.cons a j)) h
  change embedLeft B (Fin.cons a i) (Fin.cons a j)=embedLeft C (Fin.cons a i) (Fin.cons a j) at he
  simpa [embedLeft,Matrix.submatrix_apply,Matrix.kronecker_apply] using he

theorem rightHom_injective [Nonempty σ] (n : ℕ) : Function.Injective (rightHom (σ:=σ) n) := by
  intro B C h
  let a : σ := Classical.choice inferInstance
  ext i j
  have he := congrArg (fun X => X (Fin.snoc i a) (Fin.snoc j a)) h
  change embedRight B (Fin.snoc i a) (Fin.snoc j a)=embedRight C (Fin.snoc i a) (Fin.snoc j a) at he
  simpa [embedRight,Matrix.submatrix_apply,Matrix.kronecker_apply] using he

theorem castHom_injective {a b : ℕ} (h : a=b) : Function.Injective (castHom (σ:=σ) h) := by
  cases h; exact Function.injective_id

theorem centeredHom_injective [Nonempty σ] (n : ℕ) :
    Function.Injective (centeredHom (σ:=σ) n) :=
  (castHom_injective _).comp ((leftHom_injective _).comp (rightHom_injective _))

/-- The actual I ⊗ B ⊗ I embedding is isometric for the L2 operator norm. -/
theorem centeredHom_isometry [Nonempty σ] (n : ℕ) : Isometry (centeredHom (σ:=σ) n) :=
  NonUnitalStarAlgHom.isometry _ (centeredHom_injective n)

theorem algebraEmbed_norm [Nonempty σ] (n : ℕ)
    (B : Matrix (Word σ (n+n+1)) (Word σ (n+n+1)) ℂ) : ‖algebraEmbed n B‖=‖B‖ := by
  rw [← centeredHom_apply]
  exact NonUnitalStarAlgHom.norm_map _ (centeredHom_injective n) B

#print axioms centeredHom_apply
#print axioms centeredHom_injective
#print axioms centeredHom_isometry
#print axioms algebraEmbed_norm
end B22Continuation.MPSLocalStarAlgebraEmbedding
