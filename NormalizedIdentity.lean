import QFaceHermitianCone
import NormalizedConic

noncomputable section
open SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 1000000
namespace B22Continuation.NormalizedSlater

variable {κ η : Type*} [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

def observations (a : η → HermitianMatrix κ) :
    HermitianMatrix κ →ₗ[ℝ] EuclideanSpace ℝ η where
  toFun X := WithLp.toLp 2 (fun j => inner ℝ (a j) X)
  map_add' X Y := by apply PiLp.ext; intro j; simp [inner_add_right]
  map_smul' r X := by apply PiLp.ext; intro j; simp [real_inner_smul_right]

@[simp] theorem observations_apply (a : η → HermitianMatrix κ) (X : HermitianMatrix κ) (j : η) :
    observations a X j = inner ℝ (a j) X := rfl

def coefficients (g : HermitianMatrix κ) (f : η → HermitianMatrix κ) :
    Option η → HermitianMatrix κ
  | none => g
  | some j => f j

def identityPoint : HermitianMatrix κ := HermitianMatrix.ofMatrix κ 1 Matrix.isHermitian_one

def rhs : EuclideanSpace ℝ (Option η) := EuclideanSpace.single none 1

theorem constraint_equivalence (g : HermitianMatrix κ) (f : η → HermitianMatrix κ)
    (X : HermitianMatrix κ) :
    observations (coefficients g f) X = rhs ↔
      inner ℝ g X = 1 ∧ ∀ j, inner ℝ (f j) X = 0 := by
  constructor
  · intro h
    constructor
    · have he := congrArg (fun v : EuclideanSpace ℝ (Option η) => v none) h
      simpa [rhs,coefficients] using he
    · intro j
      have he := congrArg (fun v : EuclideanSpace ℝ (Option η) => v (some j)) h
      simpa [rhs,coefficients] using he
  · rintro ⟨hg,hf⟩
    apply PiLp.ext
    intro j
    cases j with
    | none => simpa [rhs,coefficients] using hg
    | some j => simpa [rhs,coefficients] using hf j

/-- The trace-zero constraints give a concrete strictly feasible point. -/
theorem normalized_identity_strict (g : HermitianMatrix κ) (f : η → HermitianMatrix κ)
    (ht : 0 < inner ℝ g (identityPoint (κ := κ)))
    (hf : ∀ j, inner ℝ (f j) (identityPoint (κ := κ)) = 0) :
    ConicProgram.IsPrimalStrictlyFeasible (V := HermitianMatrix κ)
      (V' := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone κ)
      (observations (coefficients g f)) (rhs (η := η)) := by
  let t := inner ℝ g (identityPoint (κ := κ))
  let X : HermitianMatrix κ := t⁻¹ • identityPoint
  refine ⟨X, ?_, (constraint_equivalence g f X).mpr ?_⟩
  · apply (HermitianMatrix.mem_interior_psdCone_iff_posDef κ X).mpr
    change (HermitianMatrix.toMatrix κ (t⁻¹ • identityPoint)).PosDef
    rw [HermitianMatrix.toMatrix_smul]
    rw [show HermitianMatrix.toMatrix κ identityPoint = 1 from
      HermitianMatrix.toMatrix_ofMatrix κ 1 Matrix.isHermitian_one]
    exact Matrix.PosDef.one.smul (show (0 : ℂ) < ((t⁻¹ : ℝ) : ℂ) from
      Complex.zero_lt_real.mpr (inv_pos.mpr ht))
  · constructor
    · change inner ℝ g (t⁻¹ • identityPoint) = 1
      rw [real_inner_smul_right g identityPoint t⁻¹]
      exact inv_mul_cancel₀ ht.ne'
    · intro j
      change inner ℝ (f j) (t⁻¹ • identityPoint) = 0
      rw [real_inner_smul_right (f j) identityPoint t⁻¹, hf j, mul_zero]


#print axioms constraint_equivalence
#print axioms normalized_identity_strict
end B22Continuation.NormalizedSlater
