import MPSWordNesting

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 30000
namespace B22Continuation.MPSSourceBoundaryConvention
open B22Continuation.MPSWordNesting
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

/-- The adjoint-word boundary map in the published source. -/
def sourceBoundary (V : σ → Matrix b b ℂ) (n : ℕ) (X : Matrix b b ℂ) :
    EuclideanSpace ℂ (Word σ n) := WithLp.toLp 2 (fun w => (X*(wordProduct V w)ᴴ).trace)

theorem sourceBoundary_adjoint (V : σ → Matrix b b ℂ) (n : ℕ)
    (X : Matrix b b ℂ) (w : Word σ n) :
    sourceBoundary V n Xᴴ w=star ((boundaryMap V n X) w) := by
  change (Xᴴ*(wordProduct V w)ᴴ).trace=star ((X*wordProduct V w).trace)
  rw [← Matrix.conjTranspose_mul,Matrix.trace_conjTranspose,Matrix.trace_mul_comm]

theorem source_injectivity_to_boundary (V : σ → Matrix b b ℂ) (n : ℕ)
    (hi : Function.Injective (sourceBoundary V n)) : Function.Injective (boundaryMap V n) := by
  intro X Y hXY
  have he : Xᴴ=Yᴴ := by
    apply hi
    apply PiLp.ext
    intro w
    rw [sourceBoundary_adjoint,sourceBoundary_adjoint]
    exact congrArg (fun v : EuclideanSpace ℂ (Word σ n) => star (v w)) hXY
  have hh := congrArg Matrix.conjTranspose he
  simpa only [Matrix.conjTranspose_conjTranspose] using hh

set_option pp.fullNames true in
#print axioms sourceBoundary_adjoint
set_option pp.fullNames true in
#print axioms source_injectivity_to_boundary
end B22Continuation.MPSSourceBoundaryConvention
