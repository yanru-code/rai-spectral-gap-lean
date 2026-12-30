import MPSLocalAlgebraicLimit
import Mathlib.Analysis.Normed.Module.Completion

noncomputable section
open Matrix UniformSpace
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 600000
set_option autoImplicit false
namespace B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSLocalAlgebraicLimit
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]

/-- The norm completion of the actual centered local matrix direct limit. -/
abbrev QuasiLocal (σ : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ] := Completion (LocalAlg σ)

instance : NormedAlgebra ℂ (QuasiLocal σ) where
  norm_smul_le := norm_smul_le

instance : Star (QuasiLocal σ) := ⟨Completion.map (star : LocalAlg σ → LocalAlg σ)⟩

@[simp] theorem coe_star (a : LocalAlg σ) : ((star a : LocalAlg σ) : QuasiLocal σ)=star (a : QuasiLocal σ) :=
  (Completion.map_coe (f:=star) (star_isometry.uniformContinuous) a).symm

instance : ContinuousStar (QuasiLocal σ) where
  continuous_star := Completion.continuous_map

instance : StarRing (QuasiLocal σ) where
  star_involutive x := Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a => by rw [← coe_star,← coe_star,star_star])
  star_mul x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by rw [← Completion.coe_mul,← coe_star,star_mul,Completion.coe_mul,coe_star,coe_star])
  star_add x y := Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
    (fun a b => by rw [← Completion.coe_add,← coe_star,star_add,Completion.coe_add,coe_star,coe_star])

theorem completion_star_smul (c : ℂ) (x : QuasiLocal σ) : star (c • x)=star c • star x := by
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq
      (continuous_star.comp (continuous_const_smul c))
      ((continuous_const_smul (star c)).comp continuous_star)
  · intro a
    simpa only [Completion.coe_smul,coe_star] using
      congrArg (fun z : LocalAlg σ => (z : QuasiLocal σ)) (star_smul c a)

instance : StarModule ℂ (QuasiLocal σ) where
  star_smul := completion_star_smul

instance : CStarRing (QuasiLocal σ) where
  norm_mul_self_le x := Completion.induction_on x
    (isClosed_le (by fun_prop) (by fun_prop)) (fun a => by
      rw [← coe_star,← Completion.coe_mul,Completion.norm_coe,Completion.norm_coe]
      exact CStarRing.norm_mul_self_le a)

instance : CStarAlgebra (QuasiLocal σ) where
  __ : NormedRing (QuasiLocal σ) := inferInstance
  __ : StarRing (QuasiLocal σ) := inferInstance
  __ : CompleteSpace (QuasiLocal σ) := inferInstance
  __ : CStarRing (QuasiLocal σ) := inferInstance
  __ : NormedAlgebra ℂ (QuasiLocal σ) := inferInstance
  __ : StarModule ℂ (QuasiLocal σ) := inferInstance

theorem completion_cstar_identity (x : QuasiLocal σ) : ‖star x*x‖=‖x‖*‖x‖ :=
  CStarRing.norm_star_mul_self

def completionInclusion : LocalAlg σ →⋆ₐ[ℂ] QuasiLocal σ where
  __ := Completion.coeRingHom
  commutes' _ := rfl
  map_star' := coe_star

def localToGlobal (n : ℕ) : LocalMat σ n →⋆ₐ[ℂ] QuasiLocal σ :=
  completionInclusion.comp (localInclusion n)

theorem completionInclusion_isometry : Isometry (completionInclusion (σ:=σ)) :=
  AddMonoidHomClass.isometry_of_norm _ Completion.norm_coe

theorem localToGlobal_isometry (n : ℕ) : Isometry (localToGlobal (σ:=σ) n) :=
  completionInclusion_isometry.comp (localInclusion_isometry n)

theorem dense_local_range : Dense (⋃ n, Set.range (localToGlobal (σ:=σ) n)) := by
  have h := (Completion.denseRange_coe (α:=LocalAlg σ))
  apply h.mono
  rintro x ⟨a,rfl⟩
  obtain ⟨n,B,rfl⟩ := DirectLimit.exists_eq_mk (transition (σ:=σ)) a
  exact Set.mem_iUnion.mpr ⟨n,B,rfl⟩

#print axioms completion_cstar_identity
#print axioms coe_star
#print axioms completionInclusion_isometry
#print axioms localToGlobal_isometry
#print axioms dense_local_range
end B22Continuation.MPSQuasilocalCompletion
