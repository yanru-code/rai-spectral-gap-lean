
import MPSGroundProjection
import QFaceIsometry

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 350000
namespace B22Continuation.MPSProjectedConsistency
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.MPSGroundProjection B22Continuation.QFaceIsometry
open B22Continuation.PSDTraceSupport B22Continuation.QFaceBoundaryBounds
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem traceLeft_hermitian {n : ℕ} {C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ}
    (hC : C.IsHermitian) : (traceLeft C).IsHermitian := by
  change _ᴴ = _
  ext i j
  change star (∑ a : σ, C (Fin.cons a j) (Fin.cons a i)) = ∑ a : σ, C (Fin.cons a i) (Fin.cons a j)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact congrArg (fun M : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ =>
    M (Fin.cons a i) (Fin.cons a j)) hC.eq

theorem traceRight_hermitian {n : ℕ} {C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ}
    (hC : C.IsHermitian) : (traceRight C).IsHermitian := by
  change _ᴴ = _
  ext i j
  change star (∑ a : σ, C (Fin.snoc j a) (Fin.snoc i a)) = ∑ a : σ, C (Fin.snoc i a) (Fin.snoc j a)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact congrArg (fun M : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ =>
    M (Fin.snoc i a) (Fin.snoc j a)) hC.eq

def marginalDifference (n : ℕ) : HermitianMatrix (Word σ (n+1)) →ₗ[ℝ] HermitianMatrix (Word σ n) where
  toFun C := HermitianMatrix.ofMatrix _
    (traceLeft (HermitianMatrix.toMatrix _ C) - traceRight (HermitianMatrix.toMatrix _ C))
    ((traceLeft_hermitian (HermitianMatrix.toMatrix_isHermitian _ C)).sub
      (traceRight_hermitian (HermitianMatrix.toMatrix_isHermitian _ C)))
  map_add' C D := by
    apply hermitian_ext
    simp only [HermitianMatrix.toMatrix_ofMatrix,HermitianMatrix.toMatrix_add]
    ext i j
    simp [traceLeft,traceRight,partialTraceLeft,partialTraceRight,Matrix.submatrix_apply,
      Finset.sum_add_distrib]
    ring
  map_smul' a C := by
    apply hermitian_ext
    simp only [HermitianMatrix.toMatrix_ofMatrix,HermitianMatrix.toMatrix_smul]
    ext i j
    simp [traceLeft,traceRight,partialTraceLeft,partialTraceRight,Matrix.submatrix_apply,
      Finset.mul_sum,mul_sub]

@[simp] theorem toMatrix_marginalDifference (n : ℕ) (C : HermitianMatrix (Word σ (n+1))) :
    HermitianMatrix.toMatrix _ (marginalDifference n C) =
      traceLeft (HermitianMatrix.toMatrix _ C) - traceRight (HermitianMatrix.toMatrix _ C) := by
  simp [marginalDifference]

def coboundaryH {n : ℕ} (B : HermitianMatrix (Word σ n)) : HermitianMatrix (Word σ (n+1)) :=
  HermitianMatrix.ofMatrix _ (coboundary (HermitianMatrix.toMatrix _ B))
    (coboundary_hermitian (HermitianMatrix.toMatrix_isHermitian _ B))

theorem coboundary_pairing {n : ℕ} (C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ)
    (B : Matrix (Word σ n) (Word σ n) ℂ) :
    ((traceLeft C - traceRight C) * B).trace = (C * coboundary B).trace := by
  rw [Matrix.sub_mul,Matrix.trace_sub,traceLeft_pairing,traceRight_pairing,
    coboundary,Matrix.mul_sub,Matrix.trace_sub]

theorem marginal_pairing {n : ℕ} (C : HermitianMatrix (Word σ (n+1))) (B : HermitianMatrix (Word σ n)) :
    inner ℝ B (marginalDifference n C) = inner ℝ (coboundaryH B) C := by
  rw [HermitianMatrix.inner_eq_re_trace_mul,HermitianMatrix.inner_eq_re_trace_mul]
  simp only [toMatrix_marginalDifference,coboundaryH,HermitianMatrix.toMatrix_ofMatrix]
  rw [Matrix.trace_mul_comm,coboundary_pairing,Matrix.trace_mul_comm]


theorem compression_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian) (hQQ : Q*Q=Q) (X : Matrix ι ι ℂ) :
    B22Continuation.QFaceAlgebra.compress Q X = Q * B22Continuation.QFaceAlgebra.compress Q X * Q := by
  simp only [B22Continuation.QFaceAlgebra.compress,hQ.eq]
  calc
    _ = (Q*Q) * X * (Q*Q) := by simp only [hQQ]
    _ = _ := by simp only [Matrix.mul_assoc]

#print axioms marginal_pairing
#print axioms compression_face
end B22Continuation.MPSProjectedConsistency
