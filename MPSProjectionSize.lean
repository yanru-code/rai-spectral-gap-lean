
import MPSGroundProjection
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
open Matrix
namespace B22Continuation.MPSProjectionSize
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
variable {σ b : Type*} [Fintype σ] [DecidableEq σ] [Fintype b] [DecidableEq b]

theorem groundSpace_dimension_bound (A : σ → Matrix b b ℂ) (n : ℕ) :
    Module.finrank ℂ (groundSpace A n) ≤ Fintype.card b * Fintype.card b := by
  change Module.finrank ℂ (boundaryMap A n).range ≤ Fintype.card b * Fintype.card b
  calc
    _ ≤ Module.finrank ℂ (Matrix b b ℂ) := LinearMap.finrank_range_le (boundaryMap A n)
    _ = _ := by rw [Module.finrank_matrix,Module.finrank_self,mul_one]

/-- The actual MPS complement is nonzero once the elementary physical/virtual
dimension inequality holds. Q nonzero is not imposed as a substitute assumption. -/
theorem excitedProjection_nonzero (A : σ → Matrix b b ℂ) (n : ℕ)
    (hsize : Fintype.card b * Fintype.card b < (Fintype.card σ)^n) :
    excitedProjection A n ≠ 0 := by
  intro hzero
  have hP : groundProjection A n = 1 := by
    have h := hzero
    change 1 - groundProjection A n = 0 at h
    exact (sub_eq_zero.mp h).symm
  have htop : groundSpace A n = ⊤ := by
    apply top_unique
    intro v hv
    have hp : (groundProjection A n).toEuclideanLin v ∈ groundSpace A n := by
      rw [groundProjection_linear]
      exact (groundSpace A n).starProjection_apply_mem v
    rw [hP] at hp
    change Matrix.toLpLin 2 2 (1 : Matrix (Word σ n) (Word σ n) ℂ) v ∈ groundSpace A n at hp
    rw [Matrix.toLpLin_one] at hp
    exact hp
  have hb := groundSpace_dimension_bound A n
  rw [htop,finrank_top] at hb
  have hd : Module.finrank ℂ (EuclideanSpace ℂ (Word σ n)) = (Fintype.card σ)^n := by
    rw [finrank_euclideanSpace]
    simp [Word,Fintype.card_fun]
  rw [hd] at hb
  exact (not_lt_of_ge hb) hsize

#print axioms groundSpace_dimension_bound
#print axioms excitedProjection_nonzero
end B22Continuation.MPSProjectionSize
