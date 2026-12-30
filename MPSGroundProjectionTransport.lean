import MPSGroundProjection

noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 15000
namespace B22Continuation.MPSGroundProjectionTransport
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem groundProjection_eq_of_groundSpace_eq (A B : σ → Matrix b b ℂ) (n : ℕ)
    (h : groundSpace A n=groundSpace B n) : groundProjection A n=groundProjection B n := by
  let f : Submodule ℂ (EuclideanSpace ℂ (Word σ n)) → Matrix (Word σ n) (Word σ n) ℂ :=
    fun V => LinearMap.toMatrix (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis
      (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis V.starProjection.toLinearMap
  exact congrArg f h

set_option pp.fullNames true in
#print axioms groundProjection_eq_of_groundSpace_eq
end B22Continuation.MPSGroundProjectionTransport
