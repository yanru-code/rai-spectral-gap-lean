import MPSQuasilocalCompletion

noncomputable section
open Matrix SemidefiniteProgram UniformSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
set_option maxHeartbeats 700000
set_option autoImplicit false
namespace B22Continuation.MPSQuasilocalState
open B22Continuation.MPSWordNesting B22Continuation.MPSLocalAlgebraicLimit
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.MPSLocalStateFunctionals
open B22Continuation.MPSLocalStateOperatorBound B22Continuation.MPSQuasilocalCompletion
open B22Continuation.MPSCenteredDensityCompactness B22Continuation.MPSOBCDensityFamily
open B22Continuation.MPSActualOBCCompactLimit B22Continuation.MPSOBCMarginalFF
open B22Continuation.MPSOpenAtLength B22Continuation.MPSZeroWitnessLocalFF
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
-- Exclude the unrelated generic quotient topology on DirectLimit's carrier.
-- This is the topology of the already proved operator-norm uniform structure.
local instance limitNormTopology : TopologicalSpace (LocalAlg σ) :=
  (inferInstance : UniformSpace (LocalAlg σ)).toTopologicalSpace
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜 := ℝ) (E := EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

theorem evaluation_transition (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (i j : ℕ) (h : i≤j) (B : LocalMat σ i) :
    localEvaluation F j (transition i j h B)=localEvaluation F i B := by
  induction j,h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [transition_step i j h]
    change localEvaluation F (j+1) (centeredHom j (transition i j h B))=_
    rw [centeredHom_apply,evaluation_compatible F hF,ih]

def algebraEvaluation (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) :
    LocalAlg σ →ₗ[ℂ] ℂ :=
  DirectLimit.Module.lift ℂ ℕ (LocalMat σ) (transition (σ:=σ))
    (localEvaluation F) (evaluation_transition F hF)

@[simp] theorem algebraEvaluation_local (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (n : ℕ) (B : LocalMat σ n) : algebraEvaluation F hF (localInclusion n B)=localEvaluation F n B := rfl

theorem algebraEvaluation_bound (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) :
    ∀ a, ‖algebraEvaluation F hF a‖≤‖a‖ :=
  DirectLimit.induction _ (fun n B => local_evaluation_operator_bound F n B)

def algebraState (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) : LocalAlg σ →L[ℂ] ℂ :=
  (algebraEvaluation F hF).mkContinuous 1 (fun a => by
    simpa only [one_mul] using algebraEvaluation_bound F hF a)

def globalState (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) : QuasiLocal σ →L[ℂ] ℂ :=
  (algebraState F hF).fromCompletion

@[simp] theorem globalState_coe (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (a : LocalAlg σ) : globalState F hF (a : QuasiLocal σ)=algebraEvaluation F hF a :=
  ContinuousLinearMap.fromCompletion_apply_coe _ _

/-- Every original local complex expectation is preserved, not merely Hermitian ones. -/
theorem globalState_local (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (n : ℕ) (B : LocalMat σ n) : globalState F hF (localToGlobal n B)=localEvaluation F n B := by
  exact globalState_coe F hF (localInclusion n B)

theorem globalState_normalized (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F) :
    globalState F hF 1=1 := by
  rw [← map_one (localToGlobal (σ:=σ) 0),globalState_local,evaluation_one]

theorem globalState_bound (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (x : QuasiLocal σ) : ‖globalState F hF x‖≤‖x‖ := by
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro a
    rw [globalState_coe,Completion.norm_coe]
    exact algebraEvaluation_bound F hF a

theorem algebraEvaluation_positive (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (a : LocalAlg σ) : 0≤algebraEvaluation F hF (star a*a) := by
  induction a using DirectLimit.induction with | _ n B
  rw [DirectLimit.star_def,DirectLimit.mul_def]
  change 0≤algebraEvaluation F hF (localInclusion n (star B*B))
  exact evaluation_positive F n _ (Matrix.posSemidef_conjTranspose_mul_self B)

/-- Positivity on all a* a of the actual C* completion. -/
theorem globalState_positive (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (x : QuasiLocal σ) : 0≤globalState F hF (star x*x) := by
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · intro a
    rw [← coe_star,← Completion.coe_mul,globalState_coe]
    exact algebraEvaluation_positive F hF a

theorem globalState_unique (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (f : QuasiLocal σ →L[ℂ] ℂ)
    (hf : ∀ n B, f (localToGlobal n B)=localEvaluation F n B) : f=globalState F hF := by
  ext x
  refine Completion.induction_on x ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro a
    induction a using DirectLimit.induction with | _ n B
    exact (hf n B).trans (globalState_local F hF n B).symm

theorem globalState_FF (F : DensityFamily (σ:=σ)) (hF : CenteredCompatible F)
    (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hff : ∀ n, LocalFF h n (F n))
    (n : ℕ) (i : ℤ) (hi : -(n : ℤ)≤ i ∧ i+1 ≤ (n : ℤ)) :
    globalState F hF (localToGlobal n (physicalWindow h (n+n+1) (by omega) (bondIndex n i hi)))=0 := by
  rw [globalState_local]
  change (matrix (F n)*physicalWindow h (n+n+1) _ (bondIndex n i hi)).trace=0
  rw [Matrix.trace_mul_comm,integer_bond_zero h hh F hff n i hi,Matrix.trace_zero]

#print axioms evaluation_transition
#print axioms algebraEvaluation_bound
#print axioms globalState_local
#print axioms globalState_normalized
#print axioms globalState_bound
#print axioms globalState_positive
#print axioms globalState_unique
#print axioms globalState_FF
end B22Continuation.MPSQuasilocalState
