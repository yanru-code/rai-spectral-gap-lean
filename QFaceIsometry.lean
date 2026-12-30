import QFaceAlgebra
import QFaceHermitianCone
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
namespace B22Continuation.QFaceIsometry
open B22Continuation.QFaceAlgebra
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem hermitian_ext {X Y : HermitianMatrix ι}
    (h : HermitianMatrix.toMatrix ι X = HermitianMatrix.toMatrix ι Y) : X = Y := by
  apply Subtype.ext
  exact (matrixRealLinearEquiv ι).injective h

def liftH (U : Matrix ι κ ℂ) : HermitianMatrix κ →ₗ[ℝ] HermitianMatrix ι where
  toFun X := HermitianMatrix.ofMatrix ι (lift U (HermitianMatrix.toMatrix κ X))
    (lift_hermitian U (HermitianMatrix.toMatrix_isHermitian κ X))
  map_add' X Y := by
    apply hermitian_ext
    simp [HermitianMatrix.toMatrix_add, lift, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by
    apply hermitian_ext
    simp [HermitianMatrix.toMatrix_smul, lift, mul_smul_comm, smul_mul_assoc]

def compressH (U : Matrix ι κ ℂ) : HermitianMatrix ι →ₗ[ℝ] HermitianMatrix κ where
  toFun C := HermitianMatrix.ofMatrix κ (compress U (HermitianMatrix.toMatrix ι C))
    (compress_hermitian U (HermitianMatrix.toMatrix_isHermitian ι C))
  map_add' X Y := by
    apply hermitian_ext
    simp [HermitianMatrix.toMatrix_add, compress, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by
    apply hermitian_ext
    simp [HermitianMatrix.toMatrix_smul, compress, mul_smul_comm, smul_mul_assoc]

@[simp] theorem toMatrix_liftH (U : Matrix ι κ ℂ) (X : HermitianMatrix κ) :
    HermitianMatrix.toMatrix ι (liftH U X) = lift U (HermitianMatrix.toMatrix κ X) := by
  simp [liftH]

@[simp] theorem toMatrix_compressH (U : Matrix ι κ ℂ) (C : HermitianMatrix ι) :
    HermitianMatrix.toMatrix κ (compressH U C) = compress U (HermitianMatrix.toMatrix ι C) := by
  simp [compressH]

def faceSpace (Q : Matrix ι ι ℂ) : Submodule ℝ (HermitianMatrix ι) where
  carrier := {C | HermitianMatrix.toMatrix ι C = Q * HermitianMatrix.toMatrix ι C * Q}
  zero_mem' := by simp
  add_mem' := by
    intro C D hC hD
    change HermitianMatrix.toMatrix ι (C+D) = _
    rw [HermitianMatrix.toMatrix_add, Matrix.mul_add, Matrix.add_mul, ← hC, ← hD]
  smul_mem' := by
    intro a C hC
    change HermitianMatrix.toMatrix ι (a • C) = _
    rw [HermitianMatrix.toMatrix_smul]
    simpa [mul_smul_comm, smul_mul_assoc] using congrArg ((a:ℂ) • ·) hC

instance faceInnerProductSpace (Q : Matrix ι ι ℂ) : InnerProductSpace ℝ (faceSpace Q) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := HermitianMatrix ι) (faceSpace Q)

def faceEquivH (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) :
    HermitianMatrix κ ≃ₗ[ℝ] faceSpace Q where
  toFun X := ⟨liftH U X, by
    change HermitianMatrix.toMatrix ι (liftH U X) = Q * HermitianMatrix.toMatrix ι (liftH U X) * Q
    rw [toMatrix_liftH]
    exact lift_on_face U Q hU hQ (HermitianMatrix.toMatrix κ X)⟩
  invFun C := compressH U C
  left_inv X := by
    apply hermitian_ext
    simp only [toMatrix_compressH, toMatrix_liftH, compress_lift U hU]
  right_inv C := by
    apply Subtype.ext
    apply hermitian_ext
    simp only [toMatrix_compressH, toMatrix_liftH]
    exact lift_compress U Q hQ _ C.property
  map_add' X Y := Subtype.ext (map_add (liftH U) X Y)
  map_smul' a X := Subtype.ext (map_smul (liftH U) a X)

theorem faceEquivH_inner (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) (X Y : HermitianMatrix κ) :
    inner ℝ (faceEquivH U Q hU hQ X) (faceEquivH U Q hU hQ Y) = inner ℝ X Y := by
  change inner ℝ (liftH U X) (liftH U Y) = _
  rw [HermitianMatrix.inner_eq_re_trace_mul, HermitianMatrix.inner_eq_re_trace_mul]
  simp only [toMatrix_liftH]
  exact trace_inner_isometry U hU _ _

/-- The required isometric identification with the inherited relative-face topology. -/
def faceIsometry (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) :
    HermitianMatrix κ ≃ₗᵢ[ℝ] faceSpace Q :=
  { faceEquivH U Q hU hQ with
    norm_map' := by
      intro X
      have h := faceEquivH_inner U Q hU hQ X X
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h }

theorem psd_coordinates (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) (X : HermitianMatrix κ) :
    (HermitianMatrix.toMatrix ι (faceIsometry U Q hU hQ X)).PosSemidef ↔
      X ∈ HermitianMatrix.psdCone κ := by
  change (lift U (HermitianMatrix.toMatrix κ X)).PosSemidef ↔ _
  exact lift_psd_iff U hU _

theorem observable_coordinates (U : Matrix ι κ ℂ) (X : HermitianMatrix κ)
    (A : HermitianMatrix ι) :
    inner ℝ (liftH U X) A = inner ℝ X (compressH U A) := by
  rw [HermitianMatrix.inner_eq_re_trace_mul, HermitianMatrix.inner_eq_re_trace_mul]
  simp only [toMatrix_liftH, toMatrix_compressH]
  exact congrArg Complex.re (trace_pairing U _ _)

section AdjointTransport
variable {V W Z : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem adjoint_isometric_coordinates (e : V ≃ₗᵢ[ℝ] W) (T : W →ₗ[ℝ] Z) (z : Z) :
    (T.comp e.toLinearEquiv.toLinearMap).adjoint z = e.symm (T.adjoint z) := by
  apply ext_inner_right ℝ
  intro x
  rw [LinearMap.adjoint_inner_left]
  change inner ℝ z (T (e x)) = inner ℝ (e.symm (T.adjoint z)) x
  rw [← e.inner_map_map (e.symm (T.adjoint z)) x, e.apply_symm_apply]
  exact (LinearMap.adjoint_inner_left T (e x) z).symm

theorem affine_constraints_coordinates (e : V ≃ₗᵢ[ℝ] W) (T : W →ₗ[ℝ] Z)
    (b : Z) (x : V) : (T.comp e.toLinearEquiv.toLinearMap) x = b ↔ T (e x) = b := Iff.rfl
end AdjointTransport

#print axioms faceIsometry
#print axioms psd_coordinates
#print axioms observable_coordinates
#print axioms adjoint_isometric_coordinates
#print axioms affine_constraints_coordinates
end B22Continuation.QFaceIsometry
