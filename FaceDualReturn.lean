import FaceSlater

noncomputable section
open Matrix SemidefiniteProgram
open scoped RealInnerProductSpace ComplexOrder BigOperators
set_option maxHeartbeats 1200000
namespace B22Continuation.FaceDualReturn
open B22Continuation.QFaceAlgebra B22Continuation.QFaceIsometry
open B22Continuation.NormalizedSlater B22Continuation.FaceSlater
variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]

local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem observations_adjoint (a : η → HermitianMatrix κ) (y : EuclideanSpace ℝ η) :
    ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := HermitianMatrix κ)
      (F := EuclideanSpace ℝ η) (observations a).toContinuousLinearMap y = ∑ j, y j • a j := by
  apply ext_inner_right ℝ
  intro X
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  simp only [RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro j hj
  change inner ℝ (a j) X * y j = inner ℝ (y j • a j) X
  rw [real_inner_smul_left (a j) X (y j),mul_comm]

theorem compressed_observable (U : Matrix ι κ ℂ) (X : HermitianMatrix κ)
    (A : HermitianMatrix ι) : inner ℝ (compressH U A) X = inner ℝ A (liftH U X) := by
  calc
    _ = inner ℝ X (compressH U A) := real_inner_comm _ _
    _ = inner ℝ (liftH U X) A := (observable_coordinates U X A).symm
    _ = _ := real_inner_comm _ _

def faceFeasible (Q : Matrix ι ι ℂ) (G : HermitianMatrix ι) (F : η → HermitianMatrix ι) :
    Set (HermitianMatrix ι) := { C | (HermitianMatrix.toMatrix ι C).PosSemidef ∧
      HermitianMatrix.toMatrix ι C = Q * HermitianMatrix.toMatrix ι C * Q ∧
      inner ℝ G C = 1 ∧ ∀ j, inner ℝ (F j) C = 0 }

theorem lift_feasibility (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q)
    (G : HermitianMatrix ι) (F : η → HermitianMatrix ι) (X : HermitianMatrix κ) :
    liftH U X ∈ faceFeasible Q G F ↔
      X ∈ ConicProgram.primalFeasible (V := HermitianMatrix κ)
        (V' := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone κ)
        (observations (coefficients (compressH U G) (fun j => compressH U (F j)))) rhs := by
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _)
  rw [constraint_equivalence]
  simp only [toMatrix_liftH, lift_psd_iff U hU, compressed_observable]
  have hf := lift_on_face U Q hU hQ (HermitianMatrix.toMatrix κ X)
  tauto

theorem objective_image_equality (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) (hQ : U * Uᴴ = Q)
    (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι) :
    (fun C => inner ℝ H C) '' faceFeasible Q G F =
    (fun X => inner ℝ (compressH U H) X) ''
      ConicProgram.primalFeasible (V := HermitianMatrix κ)
        (V' := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone κ)
        (observations (coefficients (compressH U G) (fun j => compressH U (F j)))) rhs := by
  ext z
  constructor
  · rintro ⟨C,hC,rfl⟩
    have hrec := lift_compressH_on_face U Q hQ C hC.2.1
    refine ⟨compressH U C, ?_, ?_⟩
    · apply (lift_feasibility U Q hU hQ G F _).mp
      rwa [hrec]
    · change inner ℝ (compressH U H) (compressH U C) = inner ℝ H C
      rw [compressed_observable,hrec]
  · rintro ⟨X,hX,rfl⟩
    exact ⟨liftH U X,(lift_feasibility U Q hU hQ G F X).mpr hX,
      (compressed_observable U X H).symm⟩

theorem dual_slack_original_coordinates (U : Matrix ι κ ℂ) (Q : Matrix ι ι ℂ)
    (hQ : U * Uᴴ = Q) (G H : HermitianMatrix ι) (F : η → HermitianMatrix ι)
    (hG : HermitianMatrix.toMatrix ι G = Q * HermitianMatrix.toMatrix ι G * Q)
    (hH : HermitianMatrix.toMatrix ι H = Q * HermitianMatrix.toMatrix ι H * Q)
    (hF : ∀ j, HermitianMatrix.toMatrix ι (F j) = Q * HermitianMatrix.toMatrix ι (F j) * Q)
    (y : EuclideanSpace ℝ (Option η))
    (hy : y ∈ ConicProgram.dualFeasible (V := HermitianMatrix κ)
      (V' := EuclideanSpace ℝ (Option η)) (HermitianMatrix.psdCone κ)
      (observations (coefficients (compressH U G) (fun j => compressH U (F j)))) (compressH U H)) :
    (HermitianMatrix.toMatrix ι (H - y none • G - ∑ j, y (some j) • F j)).PosSemidef := by
  change compressH U H - _ ∈ ProperCone.innerDual
    (HermitianMatrix.psdCone κ : Set (HermitianMatrix κ)) at hy
  rw [observations_adjoint,HermitianMatrix.innerDual_psdCone] at hy
  have hsum : (∑ j : Option η, y j • coefficients (compressH U G) (fun j => compressH U (F j)) j) =
      y none • compressH U G + ∑ j : η, y (some j) • compressH U (F j) := by
    simp [Fintype.sum_option,coefficients,add_comm]
  rw [hsum] at hy
  have hp := lift_psd U hy
  have heq : liftH U (compressH U H - (y none • compressH U G +
      ∑ j, y (some j) • compressH U (F j))) = H - y none • G - ∑ j, y (some j) • F j := by
    simp only [map_sub,map_add,map_smul,map_sum,
      lift_compressH_on_face U Q hQ G hG,lift_compressH_on_face U Q hQ H hH,
      lift_compressH_on_face U Q hQ (F _) (hF _)]
    abel
  change (HermitianMatrix.toMatrix ι (liftH U _)).PosSemidef at hp
  rwa [heq] at hp

theorem dual_objective_coordinate (y : EuclideanSpace ℝ (Option η)) :
    inner ℝ (rhs (η := η)) y = y none := by
  simp [rhs,EuclideanSpace.inner_single_left]

#print axioms observations_adjoint
#print axioms lift_feasibility
#print axioms objective_image_equality
#print axioms dual_slack_original_coordinates
#print axioms dual_objective_coordinate
end B22Continuation.FaceDualReturn
