import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Matrix
open scoped ComplexOrder
namespace B22Continuation.QFaceAlgebra
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def lift (U : Matrix ι κ ℂ) (X : Matrix κ κ ℂ) : Matrix ι ι ℂ := U * X * Uᴴ
def compress (U : Matrix ι κ ℂ) (C : Matrix ι ι ℂ) : Matrix κ κ ℂ := Uᴴ * C * U

theorem compress_lift (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (X : Matrix κ κ ℂ) :
    compress U (lift U X) = X := by
  calc
    _ = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [compress, lift, Matrix.mul_assoc]
    _ = X := by rw [hU, Matrix.one_mul, Matrix.mul_one]

theorem lift_compress (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ) (hQ : U * Uᴴ = Q)
    (C : Matrix ι ι ℂ) (hC : C = Q * C * Q) : lift U (compress U C) = C := by
  calc
    _ = (U * Uᴴ) * C * (U * Uᴴ) := by simp only [lift, compress, Matrix.mul_assoc]
    _ = C := by rw [hQ, ← hC]

theorem lift_on_face (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) (X : Matrix κ κ ℂ) :
    lift U X = Q * lift U X * Q := by
  rw [← hQ]
  symm
  calc
    _ = U * ((Uᴴ * U) * X * (Uᴴ * U)) * Uᴴ := by simp only [lift, Matrix.mul_assoc]
    _ = lift U X := by rw [hU, Matrix.one_mul, Matrix.mul_one]; rfl

theorem lift_hermitian (U : Matrix ι κ ℂ) {X : Matrix κ κ ℂ} (hX : X.IsHermitian) :
    (lift U X).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose U hX

theorem compress_hermitian (U : Matrix ι κ ℂ) {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    (compress U C).IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul U hC

theorem lift_psd (U : Matrix ι κ ℂ) {X : Matrix κ κ ℂ} (hX : X.PosSemidef) :
    (lift U X).PosSemidef := hX.mul_mul_conjTranspose_same U

theorem compress_psd (U : Matrix ι κ ℂ) {C : Matrix ι ι ℂ} (hC : C.PosSemidef) :
    (compress U C).PosSemidef := hC.conjTranspose_mul_mul_same U

theorem lift_psd_iff (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (X : Matrix κ κ ℂ) :
    (lift U X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro h
    simpa only [compress_lift U hU] using compress_psd U h
  · exact lift_psd U

theorem compress_psd_iff_on_face (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hQ : U * Uᴴ = Q) (C : Matrix ι ι ℂ) (hC : C = Q * C * Q) :
    (compress U C).PosSemidef ↔ C.PosSemidef := by
  constructor
  · intro h
    simpa only [lift_compress U Q hQ C hC] using lift_psd U h
  · exact compress_psd U

theorem trace_lift (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1) (X : Matrix κ κ ℂ) :
    (lift U X).trace = X.trace := by
  rw [lift, Matrix.trace_mul_comm (U * X) Uᴴ, ← Matrix.mul_assoc, hU, Matrix.one_mul]

theorem trace_pairing (U : Matrix ι κ ℂ) (X : Matrix κ κ ℂ) (A : Matrix ι ι ℂ) :
    (lift U X * A).trace = (X * compress U A).trace := by
  calc
    _ = ((X * Uᴴ * A) * U).trace := by
      simpa only [lift, Matrix.mul_assoc] using Matrix.trace_mul_comm U (X * Uᴴ * A)
    _ = _ := by simp only [compress, Matrix.mul_assoc]

theorem lift_product (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (X Y : Matrix κ κ ℂ) : lift U X * lift U Y = lift U (X * Y) := by
  calc
    _ = U * (X * (Uᴴ * U) * Y) * Uᴴ := by simp only [lift, Matrix.mul_assoc]
    _ = lift U (X * Y) := by rw [hU, Matrix.mul_one]; rfl

theorem trace_inner_isometry (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (X Y : Matrix κ κ ℂ) :
    (lift U X * lift U Y).trace.re = (X * Y).trace.re := by
  rw [lift_product U hU, trace_lift U hU]

def hermitianFace (Q : Matrix ι ι ℂ) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {C | C.IsHermitian ∧ C = Q * C * Q}
  zero_mem' := by simp
  add_mem' := by
    rintro C D ⟨hC,hCQ⟩ ⟨hD,hDQ⟩
    exact ⟨hC.add hD, by rw [Matrix.mul_add, Matrix.add_mul, ← hCQ, ← hDQ]⟩
  smul_mem' := by
    rintro a C ⟨hC,hCQ⟩
    exact ⟨hC.smul (IsSelfAdjoint.all a), by simpa [mul_smul_comm, smul_mul_assoc] using congrArg (a • ·) hCQ⟩

def hermitianSpace (κ : Type*) [Fintype κ] : Submodule ℝ (Matrix κ κ ℂ) where
  carrier := {X | X.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' := fun hx hy => hx.add hy
  smul_mem' := fun a X hx => hx.smul (IsSelfAdjoint.all a)

/-- Real linear equivalence, not an arbitrary complex-linear identification. -/
def faceEquiv (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q) :
    hermitianSpace κ ≃ₗ[ℝ] hermitianFace Q where
  toFun X := ⟨lift U X, lift_hermitian U X.property, lift_on_face U Q hU hQ X⟩
  invFun C := ⟨compress U C, compress_hermitian U C.property.1⟩
  left_inv X := Subtype.ext (compress_lift U hU X)
  right_inv C := Subtype.ext (lift_compress U Q hQ C C.property.2)
  map_add' X Y := Subtype.ext (by simp [lift, Matrix.mul_add, Matrix.add_mul])
  map_smul' a X := Subtype.ext (by simp [lift, mul_smul_comm, smul_mul_assoc])

#print axioms compress_lift
#print axioms lift_compress
#print axioms lift_psd_iff
#print axioms compress_psd_iff_on_face
#print axioms trace_lift
#print axioms trace_pairing
#print axioms trace_inner_isometry
#print axioms faceEquiv
end B22Continuation.QFaceAlgebra
