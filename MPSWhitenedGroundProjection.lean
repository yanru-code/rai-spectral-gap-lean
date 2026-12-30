import MPSWhiteningPullback
import MPSManuscriptCoordinates

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
set_option maxHeartbeats 650000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSWhitenedGroundProjection
open B22Continuation.MPSWordNesting B22Continuation.MPSWordSpan
open B22Continuation.MPSWordEndpointChoi B22Continuation.MPSWordCPMinorization
open B22Continuation.MPSCanonicalWhitening B22Continuation.MPSWhiteningPullback
open B22Continuation.MPSGroundProjection B22Continuation.MPSManuscriptCoordinates
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem gamma_ground_range (A : σ → Matrix b b ℂ) (j : ℕ)
    (v : EuclideanSpace ℂ (Word σ j)) :
    (∃ x : b×b → ℂ, gamma A j*ᵥx=v.ofLp) ↔ v ∈ groundSpace A j := by
  have he : ∀ x : b×b → ℂ, WithLp.toLp 2 (gamma A j*ᵥx)=
      manuscriptMap A j (fun a b => x (a,b)) := by
    intro x
    apply PiLp.ext
    intro w
    exact (manuscriptMap_entry A j (fun a b => x (a,b)) w).symm
  rw [← manuscript_range_eq]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun a b => x (a,b),?_⟩
    rw [← he,hx]
  · rintro ⟨B,rfl⟩
    refine ⟨fun ab => B ab.1 ab.2,?_⟩
    have hh := congrArg WithLp.ofLp (he (fun ab => B ab.1 ab.2))
    exact hh

theorem actualU_ground_range (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (j : ℕ) (v : EuclideanSpace ℂ (Word σ j)) :
    (∃ x : b×b → ℂ, actualU A rho j*ᵥx=v.ofLp) ↔ v ∈ groundSpace A j := by
  change v.ofLp ∈ Set.range (actualU A rho j).mulVec ↔ _
  rw [actualU_range A rho hrho j]
  exact gamma_ground_range A j v

theorem actualU_injective (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (j : ℕ) (hs : wordSpan A j=⊤) :
    Function.Injective (actualU A rho j).mulVec := by
  have hS : ((1 : Matrix b b ℂ) ⊗ₖ rho).PosDef := Matrix.PosDef.one.kronecker hrho
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit (invRoot_properties _ hS).2.1
  apply gamma_column_injective A j hs
  simpa only [actualU,actualW,Matrix.mulVec_mulVec] using hxy

/-- The actual MPS ground projection equals the whitening range projector,
not an assumed support projection. Valid for the original word-span input. -/
theorem actualU_projector (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (j : ℕ) (hs : wordSpan A j=⊤) :
    actualU A rho j*leftInverse (actualU A rho j)=groundProjection A j := by
  let U := actualU A rho j
  let E := U*leftInverse U
  let P := groundProjection A j
  have hU := actualU_injective A rho hrho j hs
  have hLU := leftInverse_mul U hU
  have hEP : (1-E)*P=0 := by
    apply annihilation_projection_product A j
    intro v hv
    obtain ⟨x,hx⟩ := (actualU_ground_range A rho hrho j v).mpr hv
    rw [← hx,Matrix.mulVec_mulVec]
    have he : (1-E)*U=0 := by
      dsimp [E]
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hLU,Matrix.mul_one,sub_self]
    rw [he,Matrix.zero_mulVec]
  have hEP' : E*P=P := by
    have hh : P-E*P=0 := by simpa only [Matrix.sub_mul,Matrix.one_mul] using hEP
    exact (sub_eq_zero.mp hh).symm
  have hPU : P*U=U := by
    ext a c
    have hv : WithLp.toLp 2 (U*ᵥPi.single c 1) ∈ groundSpace A j :=
      (actualU_ground_range A rho hrho j _).mp ⟨Pi.single c 1,rfl⟩
    have hh := groundProjection_fixes A j hv
    rw [Matrix.mulVec_mulVec] at hh
    simpa using congrFun hh a
  have hPE : P*E=E := by dsimp [E]; rw [← Matrix.mul_assoc,hPU]
  have hE : E.IsHermitian := by
    have hh := Matrix.isHermitian_conjTranspose_mul_mul Uᴴ
      (Matrix.isHermitian_conjTranspose_mul_self U).inv
    simpa only [E,leftInverse,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hh
  have hP : P.IsHermitian := groundProjection_hermitian A j
  have hh := congrArg Matrix.conjTranspose hPE
  have hEP'' : E*P=E := by
    simpa only [Matrix.conjTranspose_mul,hE.eq,hP.eq] using hh
  exact hEP''.symm.trans hEP'

#print axioms gamma_ground_range
#print axioms actualU_ground_range
#print axioms actualU_injective
#print axioms actualU_projector
end B22Continuation.MPSWhitenedGroundProjection
