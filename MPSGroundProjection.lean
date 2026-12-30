
import MPSBoundaryTensor
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Hermitian

noncomputable section
open Matrix
open scoped ComplexOrder
namespace B22Continuation.MPSGroundProjection
open B22Continuation.MPSWordNesting B22Continuation.MPSBoundaryTensor
open B22Continuation.PSDTraceSupport
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

def groundProjection (A : σ → Matrix b b ℂ) (n : ℕ) : Matrix (Word σ n) (Word σ n) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis
    (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis (groundSpace A n).starProjection.toLinearMap
def excitedProjection (A : σ → Matrix b b ℂ) (n : ℕ) : Matrix (Word σ n) (Word σ n) ℂ :=
  1 - groundProjection A n

theorem groundProjection_linear (A : σ → Matrix b b ℂ) (n : ℕ) :
    (groundProjection A n).toEuclideanLin = (groundSpace A n).starProjection.toLinearMap := by
  exact Matrix.toLin_toMatrix (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis
    (EuclideanSpace.basisFun (Word σ n) ℂ).toBasis (groundSpace A n).starProjection.toLinearMap

theorem groundProjection_hermitian (A : σ → Matrix b b ℂ) (n : ℕ) :
    (groundProjection A n).IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rw [groundProjection_linear]
  exact (groundSpace A n).starProjection_isSymmetric

theorem groundProjection_idempotent (A : σ → Matrix b b ℂ) (n : ℕ) :
    groundProjection A n * groundProjection A n = groundProjection A n := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (_ * _) = Matrix.toLpLin 2 2 _
  rw [Matrix.toLpLin_mul 2 2 2]
  change (groundProjection A n).toEuclideanLin ∘ₗ (groundProjection A n).toEuclideanLin = _
  rw [groundProjection_linear]
  exact (groundSpace A n).isSymmetricProjection_starProjection.isIdempotentElem

theorem excitedProjection_hermitian (A : σ → Matrix b b ℂ) (n : ℕ) :
    (excitedProjection A n).IsHermitian := Matrix.isHermitian_one.sub (groundProjection_hermitian A n)

theorem excitedProjection_idempotent (A : σ → Matrix b b ℂ) (n : ℕ) :
    excitedProjection A n * excitedProjection A n = excitedProjection A n :=
  complement_idempotent (groundProjection_idempotent A n)

theorem excited_ground_zero (A : σ → Matrix b b ℂ) (n : ℕ) :
    excitedProjection A n * groundProjection A n = 0 := by
  simp only [excitedProjection,Matrix.sub_mul,Matrix.one_mul,
    groundProjection_idempotent,sub_self]

theorem groundProjection_fixes (A : σ → Matrix b b ℂ) (n : ℕ)
    {v : EuclideanSpace ℂ (Word σ n)} (hv : v ∈ groundSpace A n) :
    groundProjection A n *ᵥ v.ofLp = v.ofLp := by
  have hp : (groundProjection A n).toEuclideanLin v = v := by
    rw [groundProjection_linear]
    exact (groundSpace A n).starProjection_eq_self_iff.mpr hv
  exact congrArg WithLp.ofLp hp

theorem face_annihilates_ground (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hB : B = excitedProjection A n * B * excitedProjection A n)
    {v : EuclideanSpace ℂ (Word σ n)} (hv : v ∈ groundSpace A n) : B *ᵥ v.ofLp = 0 := by
  have hBQ := (face_left_right (excitedProjection_idempotent A n) hB).2
  have hBP : B * groundProjection A n = 0 := by
    calc
      _ = (B * excitedProjection A n) * groundProjection A n := by rw [hBQ]
      _ = B * (excitedProjection A n * groundProjection A n) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [excited_ground_zero,Matrix.mul_zero]
  rw [← groundProjection_fixes A n hv,Matrix.mulVec_mulVec,hBP,Matrix.zero_mulVec]

theorem leftEmbedding_annihilates (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hB : B = excitedProjection A n * B * excitedProjection A n)
    {v : EuclideanSpace ℂ (Word σ (n+1))} (hv : v ∈ groundSpace A (n+1)) :
    embedLeft B *ᵥ v.ofLp = 0 := by
  funext u
  obtain ⟨⟨a,w⟩,hu⟩ := (firstSplit n).symm.surjective u
  rw [← hu,firstSplit_symm,embedLeft_mulVec]
  exact congrFun (face_annihilates_ground A n B hB (left_nesting A n hv a)) w

theorem rightEmbedding_annihilates (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hB : B = excitedProjection A n * B * excitedProjection A n)
    {v : EuclideanSpace ℂ (Word σ (n+1))} (hv : v ∈ groundSpace A (n+1)) :
    embedRight B *ᵥ v.ofLp = 0 := by
  funext u
  obtain ⟨⟨w,a⟩,hu⟩ := (lastSplit n).symm.surjective u
  rw [← hu,lastSplit_symm,embedRight_mulVec]
  exact congrFun (face_annihilates_ground A n B hB (right_nesting A n hv a)) w

theorem annihilation_projection_product (A : σ → Matrix b b ℂ) (n : ℕ)
    (E : Matrix (Word σ n) (Word σ n) ℂ)
    (hE : ∀ v ∈ groundSpace A n, E *ᵥ v.ofLp = 0) : E * groundProjection A n = 0 := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (_ * _) = Matrix.toLpLin 2 2 0
  rw [Matrix.toLpLin_mul 2 2 2,map_zero]
  apply LinearMap.ext
  intro v
  have hv : (groundProjection A n).toEuclideanLin v ∈ groundSpace A n := by
    rw [groundProjection_linear]
    exact (groundSpace A n).starProjection_apply_mem v
  change WithLp.toLp 2 (E *ᵥ ((groundProjection A n).toEuclideanLin v).ofLp) = 0
  rw [hE _ hv]
  rfl

def coboundary {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ := embedLeft B - embedRight B

theorem coboundary_hermitian {n : ℕ} {B : Matrix (Word σ n) (Word σ n) ℂ}
    (hB : B.IsHermitian) : (coboundary B).IsHermitian :=
  (embedLeft_hermitian hB).sub (embedRight_hermitian hB)

theorem coboundary_trace_zero {n : ℕ} (B : Matrix (Word σ n) (Word σ n) ℂ) :
    (coboundary B).trace = 0 := by
  rw [coboundary,Matrix.trace_sub,embeddings_equal_trace,sub_self]

/-- Derived from the literal MPS word products and their two slicings, not assumed. -/
theorem coboundary_ground_annihilation (A : σ → Matrix b b ℂ) (n : ℕ)
    (B : Matrix (Word σ n) (Word σ n) ℂ)
    (hB : B = excitedProjection A n * B * excitedProjection A n) :
    coboundary B * (1 - excitedProjection A (n+1)) = 0 := by
  have hP : 1 - excitedProjection A (n+1) = groundProjection A (n+1) := by
    simp [excitedProjection]
  rw [hP,coboundary,Matrix.sub_mul]
  rw [annihilation_projection_product A (n+1) (embedLeft B)
    (fun v hv => leftEmbedding_annihilates A n B hB hv)]
  rw [annihilation_projection_product A (n+1) (embedRight B)
    (fun v hv => rightEmbedding_annihilates A n B hB hv),sub_self]

#print axioms groundProjection_hermitian
#print axioms groundProjection_idempotent
#print axioms excitedProjection_hermitian
#print axioms excitedProjection_idempotent
#print axioms face_annihilates_ground
#print axioms leftEmbedding_annihilates
#print axioms rightEmbedding_annihilates
#print axioms coboundary_trace_zero
#print axioms coboundary_ground_annihilation
end B22Continuation.MPSGroundProjection
