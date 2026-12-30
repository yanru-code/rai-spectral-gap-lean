import MPSCanonicalDensity
import MPSLocalStateOperatorBound
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
namespace B22Continuation.MPSLocalExcitationPreparation
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSFaithfulDensity B22Continuation.MPSCanonicalDensity
variable {i j : Type*} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

theorem full_column_gram_isUnit (C : Matrix i j ℂ) (hC : Function.Injective C.mulVec) :
    IsUnit (Cᴴ*C) := by
  have hp := Matrix.posSemidef_conjTranspose_mul_self C
  apply Matrix.PosDef.isUnit
  apply hp.posDef_iff_mulVec_injective.mpr
  intro x y hxy
  apply hC
  have hz : (Cᴴ*C)*ᵥ(x-y)=0 := by rw [Matrix.mulVec_sub,hxy,sub_self]
  have hh := (Matrix.conjTranspose_mul_self_mulVec_eq_zero C (x-y)).mp hz
  exact sub_eq_zero.mp (by simpa only [Matrix.mulVec_sub] using hh)

def prepareOperator (C Z : Matrix i j ℂ) : Matrix i i ℂ := Z*(Cᴴ*C)⁻¹*Cᴴ

/-- An explicit LOCAL physical matrix, not an assumed excitation operator. -/
theorem prepareOperator_mul (C Z : Matrix i j ℂ) (hC : Function.Injective C.mulVec) :
    prepareOperator C Z*C=Z := by
  have hu := full_column_gram_isUnit C hC
  have hi := Matrix.nonsing_inv_mul (Cᴴ*C) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc
    _ = Z*((Cᴴ*C)⁻¹*(Cᴴ*C)) := by simp only [prepareOperator,Matrix.mul_assoc]
    _ = Z := by rw [hi,Matrix.mul_one]

theorem physical_local_action (C Z : Matrix i j ℂ) (hC : Function.Injective C.mulVec) :
    (prepareOperator C Z ⊗ₖ (1 : Matrix j j ℂ))*ᵥ(fun p : i×j => C p.1 p.2)=
      (fun p : i×j => Z p.1 p.2) := by
  funext p
  have he := congrArg (fun M : Matrix i j ℂ => M p.1 p.2) (prepareOperator_mul C Z hC)
  simpa [Matrix.mulVec,dotProduct,Matrix.kronecker_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Matrix.mul_apply] using he

variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem boundary_column_injective (A : σ → Matrix b b ℂ) (k : ℕ) (hspan : wordSpan A k=⊤) :
    Function.Injective (boundaryMatrix A k).mulVec := by
  intro x y hxy
  let Bx : Matrix b b ℂ := fun a b => x (a,b)
  let By : Matrix b b ℂ := fun a b => y (a,b)
  have hx : boundaryMatrix A k*ᵥx=(boundaryMap A k Bx).ofLp := boundaryMatrix_mulVec A k Bx
  have hy : boundaryMatrix A k*ᵥy=(boundaryMap A k By).ofLp := boundaryMatrix_mulVec A k By
  have hm : boundaryMap A k Bx=boundaryMap A k By := by
    apply PiLp.ext
    intro w
    exact congrFun (hx.symm.trans (hxy.trans hy)) w
  have hb := boundaryMap_injective_of_wordSpan A k hspan hm
  funext p
  exact congrArg (fun B : Matrix b b ℂ => B p.1 p.2) hb

def coefficient (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ) :=
  boundaryMatrix A k*virtualWeight (CFC.sqrt rho)

/-- Basis-free version of sqrt(rho_b) A^w_bc, valid for non-diagonal rho. -/
theorem coefficient_entry (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ) (k : ℕ)
    (w : Word σ k) (cb : b×b) : coefficient A rho k w cb=(CFC.sqrt rho*wordProduct A w) cb.2 cb.1 := by
  exact congrArg (fun M : Matrix (Word σ k) (b×b) ℂ => M w cb) (boundaryMatrix_weight A k (CFC.sqrt rho))

theorem coefficient_column_injective (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (k : ℕ) (hspan : wordSpan A k=⊤) :
    Function.Injective (coefficient A rho k).mulVec := by
  have hs : IsUnit (CFC.sqrt rho) := (CFC.isUnit_sqrt_iff rho hrho.posSemidef.nonneg).mpr hrho.isUnit
  have hst : IsUnit (CFC.sqrt rho)ᵀ := (Matrix.isUnit_transpose (CFC.sqrt rho)).mpr hs
  have hq : IsUnit (virtualWeight (CFC.sqrt rho)) := Matrix.IsUnit.kronecker isUnit_one hst
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit hq
  apply boundary_column_injective A k hspan
  simpa only [coefficient,Matrix.mulVec_mulVec] using hxy

/-- Every virtual/core vector is prepared by an explicit physical-core matrix.
No uniform norm bound on this matrix is asserted or needed. -/
theorem mps_local_preparation (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (k : ℕ) (hspan : wordSpan A k=⊤)
    (Z : Matrix (Word σ k) (b×b) ℂ) :
    (prepareOperator (coefficient A rho k) Z ⊗ₖ (1 : Matrix (b×b) (b×b) ℂ))*ᵥ
      (fun p : Word σ k×(b×b) => coefficient A rho k p.1 p.2)=(fun p => Z p.1 p.2) :=
  physical_local_action _ _ (coefficient_column_injective A rho hrho k hspan)

#print axioms full_column_gram_isUnit
#print axioms prepareOperator_mul
#print axioms physical_local_action
#print axioms boundary_column_injective
#print axioms coefficient_entry
#print axioms coefficient_column_injective
#print axioms mps_local_preparation
end B22Continuation.MPSLocalExcitationPreparation
