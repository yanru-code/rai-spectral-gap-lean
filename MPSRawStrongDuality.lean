import MPSRawSDPLinearCoordinates
import MPSRawExplicitFeasibility

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawStrongDuality
open B22Continuation.MPSWordNesting B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSRawFiniteSlater B22Continuation.MPSRawExplicitFeasibility
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSBoundaryTensor B22Continuation.QFaceIsometry
open B22Continuation.NormalizedSlater
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜:=ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def fullRawFeasible (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n) :
    Set (Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ) :=
  {C | C.PosSemidef ∧ (C*physicalWindow h (n+1) (by omega) 0).trace=1 ∧ traceLeft C=traceRight C}
def fullRawObjectiveImage (h : Matrix (Word σ 2) (Word σ 2) ℂ) (n : ℕ) (hn : 3≤n) :=
  (fun C : Matrix (Word σ (n+1)) (Word σ (n+1)) ℂ => (C*cutoffJ h (n+1) (by omega)).trace.re) ''
    fullRawFeasible h n hn

theorem full_matrix_feasibility_iff (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (n : ℕ) (hn : 3≤n) (X : HermitianMatrix (Word σ (n+1))) :
    X ∈ matrixFeasible (prefixH h hh n hn) (fullCoefficient n) ↔
      HermitianMatrix.toMatrix _ X ∈ fullRawFeasible h n hn := by
  have hnorm : inner ℝ (prefixH h hh n hn) X=1 ↔
      (HermitianMatrix.toMatrix _ X*physicalWindow h (n+1) (by omega) 0).trace=1 := by
    simpa only [prefixH,HermitianMatrix.toMatrix_ofMatrix] using
      (B22Continuation.MPSBetaOptimization.normalization_iff (prefixH h hh n hn) X).symm
  have hcons : (∀ j,inner ℝ (fullCoefficient n j) X=0) ↔
      traceLeft (HermitianMatrix.toMatrix _ X)=traceRight (HermitianMatrix.toMatrix _ X) := by
    rw [full_constraint_iff]
    constructor
    · intro hz
      have he := congrArg (HermitianMatrix.toMatrix _) hz
      simpa only [toMatrix_marginalDifference,HermitianMatrix.toMatrix_zero,sub_eq_zero] using he
    · intro hz
      apply hermitian_ext
      simp only [toMatrix_marginalDifference,hz,sub_self,HermitianMatrix.toMatrix_zero]
  change (_ ∧ _=_) ↔ (_ ∧ _ ∧ _)
  rw [constraint_equivalence,hnorm,hcons]
  rfl

theorem full_objective_image_eq (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 3≤n) :
    (fun X => inner ℝ (objectiveH h hh hup n hn) X) ''
      matrixFeasible (prefixH h hh n hn) (fullCoefficient n)=fullRawObjectiveImage h n hn := by
  have he (X : HermitianMatrix (Word σ (n+1))) :
      inner ℝ (objectiveH h hh hup n hn) X=
        (HermitianMatrix.toMatrix _ X*cutoffJ h (n+1) (by omega)).trace.re := by
    rw [HermitianMatrix.inner_eq_re_trace_mul]
    simp only [objectiveH,HermitianMatrix.toMatrix_ofMatrix]
    rw [Matrix.trace_mul_comm]
  ext v
  constructor
  · rintro ⟨X,hX,rfl⟩
    exact ⟨HermitianMatrix.toMatrix _ X,(full_matrix_feasibility_iff h hh n hn X).mp hX,(he X).symm⟩
  · rintro ⟨C,hC,rfl⟩
    let X := HermitianMatrix.ofMatrix _ C hC.1.isHermitian
    have hX : HermitianMatrix.toMatrix _ X=C := HermitianMatrix.toMatrix_ofMatrix _ _ _
    refine ⟨X,(full_matrix_feasibility_iff h hh n hn X).mpr (by rwa [hX]),?_⟩
    change inner ℝ (objectiveH h hh hup n hn) X=(C*cutoffJ h (n+1) (by omega)).trace.re
    rw [he,hX]

/-- Actual original raw SDP: finite optimum, attained original Hermitian
certificate, strong duality and arbitrary near-optimal full-consistent PSD
matrices. No MPS, compact feasible set or matrix-dual attainment assumption. -/
theorem original_raw_strong_duality (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hne : h≠0) (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (n : ℕ) (hn : 3≤n) :
    ∃ Y : Matrix (Word σ n) (Word σ n) ℂ,Y.IsHermitian ∧
      (conservativeSlack h (n+1) (by omega) (conservativeOptimum h (n+1) (by omega)) Y).PosSemidef ∧
      IsGLB (fullRawObjectiveImage h n hn) (conservativeOptimum h (n+1) (by omega)) ∧
      (∀ zeta : ℝ,0<zeta → ∃ C ∈ fullRawFeasible h n hn,
        (C*cutoffJ h (n+1) (by omega)).trace.re<conservativeOptimum h (n+1) (by omega)+zeta) := by
  obtain ⟨delta0,Y0,hY0,hcert0⟩ := raw_values_nonempty h hh hup (n+1) (by omega)
  let B0 := HermitianMatrix.ofMatrix _ Y0 hY0
  have hcert : (HermitianMatrix.toMatrix _ (objectiveH h hh hup n hn-delta0 • prefixH h hh n hn+
      ∑ j,(fullBasis n).repr B0 j • fullCoefficient n j)).PosSemidef := by
    rw [← auxiliary_to_coefficients,raw_slack_coordinates]
    simpa only [B0,HermitianMatrix.toMatrix_ofMatrix] using hcert0
  have ht := prefix_trace_positive h hh hne n hn
  have hF (j : RawIndex (σ:=σ) n) : inner ℝ (fullCoefficient n j) (identityPoint (κ:=Word σ (n+1)))=0 := by
    simp only [HermitianMatrix.inner_eq_re_trace_mul,identityPoint,HermitianMatrix.toMatrix_ofMatrix,
      Matrix.mul_one,MPSRawSDPLinearCoordinates.coefficient_trace_zero,Complex.zero_re]
  obtain ⟨p,a,hglb,hgreat,hcertp,hnear,_⟩ := finite_slater_from_certificate
    (prefixH h hh n hn) (objectiveH h hh hup n hn) (fullCoefficient n) ht hF
    delta0 (fun j => (fullBasis n).repr B0 j) hcert
  have hp : p=conservativeOptimum h (n+1) (by omega) := by
    have he := hgreat.csSup_eq
    rw [certificate_values_eq] at he
    exact he.symm
  subst p
  rw [full_objective_image_eq] at hglb
  rw [coefficients_to_auxiliary,raw_slack_coordinates] at hcertp
  refine ⟨HermitianMatrix.toMatrix _ (∑ j,a j • fullBasis n j),
    HermitianMatrix.toMatrix_isHermitian _ _,hcertp,hglb,?_⟩
  intro zeta hzeta
  obtain ⟨X,hX,hv⟩ := hnear zeta hzeta
  refine ⟨HermitianMatrix.toMatrix _ X,(full_matrix_feasibility_iff h hh n hn X).mp hX,?_⟩
  rw [HermitianMatrix.inner_eq_re_trace_mul] at hv
  simp only [objectiveH,HermitianMatrix.toMatrix_ofMatrix] at hv
  rwa [Matrix.trace_mul_comm] at hv

#print axioms full_matrix_feasibility_iff
#print axioms full_objective_image_eq
#print axioms original_raw_strong_duality
end B22Continuation.MPSRawStrongDuality
