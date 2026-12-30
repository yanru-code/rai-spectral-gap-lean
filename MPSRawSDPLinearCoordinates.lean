import MPSRawFiniteSlater
import MPSRawWeightedBoundary

noncomputable section
open Matrix SemidefiniteProgram
open scoped ComplexOrder RealInnerProductSpace
set_option maxHeartbeats 180000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSRawSDPLinearCoordinates
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSProjectedConsistency B22Continuation.MPSRawFiniteSlater
open B22Continuation.MPSConservativeSoundness B22Continuation.MPSConservativePeriodicSDP
open B22Continuation.MPSRawPrimalPositivity B22Continuation.MPSRawWeightedBoundary
open B22Continuation.MPSOpenAtLength B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.QFaceIsometry B22Continuation.MPSNormalizedBuffer
open B22Continuation.MPSOriginalPeriodicGap B22Continuation.MPSPaddingTransport
open B22Continuation.MPSLocalStarAlgebraEmbedding B22Continuation.MPSLocalParent
open B22Continuation.NormalizedSlater
variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
local instance ambientRealHilbert (θ : Type*) [Fintype θ] :
    InnerProductSpace ℝ (EuclideanSpace ℂ (θ × θ)) :=
  PiLp.innerProductSpace (𝕜:=ℝ) (fun _ : θ × θ => ℂ)
local instance hermitianRealHilbert (θ : Type*) [Fintype θ] : InnerProductSpace ℝ (HermitianMatrix θ) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=EuclideanSpace ℂ (θ × θ)) (hermitianSubmodule θ)

def fullAdjoint (n : ℕ) := LinearMap.adjoint (𝕜:=ℝ)
  (E:=HermitianMatrix (Word σ (n+1))) (F:=HermitianMatrix (Word σ n)) (marginalDifference n)
def fullBasis (n : ℕ) := stdOrthonormalBasis ℝ (HermitianMatrix (Word σ n))
abbrev RawIndex (n : ℕ) := Fin (Module.finrank ℝ (HermitianMatrix (Word σ n)))
def fullCoefficient (n : ℕ) (j : RawIndex (σ:=σ) n) := fullAdjoint n (fullBasis n j)

theorem fullAdjoint_formula (n : ℕ) (Y : HermitianMatrix (Word σ n)) :
    fullAdjoint n Y=coboundaryH Y := by
  apply ext_inner_right ℝ
  intro C
  rw [fullAdjoint,LinearMap.adjoint_inner_left,marginal_pairing]

theorem coefficient_trace_zero (n : ℕ) (j : RawIndex (σ:=σ) n) :
    (HermitianMatrix.toMatrix _ (fullCoefficient n j)).trace=0 := by
  simp only [fullCoefficient,fullAdjoint_formula,coboundaryH,HermitianMatrix.toMatrix_ofMatrix]
  exact coboundary_trace_zero _

theorem coefficients_to_auxiliary (n : ℕ) (a : RawIndex (σ:=σ) n → ℝ) :
    ∑ j,a j • fullCoefficient n j=fullAdjoint n (∑ j,a j • fullBasis n j) := by
  simp only [map_sum,map_smul,fullCoefficient]

theorem auxiliary_to_coefficients (n : ℕ) (Y : HermitianMatrix (Word σ n)) :
    fullAdjoint n Y=∑ j,(fullBasis n).repr Y j • fullCoefficient n j := by
  have he := congrArg (fullAdjoint n) ((fullBasis n).sum_repr Y)
  simp only [map_sum,map_smul,fullCoefficient] at he
  exact he.symm

theorem full_constraint_iff (n : ℕ) (X : HermitianMatrix (Word σ (n+1))) :
    (∀ j,inner ℝ (fullCoefficient n j) X=0) ↔ marginalDifference n X=0 := by
  constructor
  · intro hf
    apply (fullBasis (σ:=σ) n).repr.injective
    rw [show (fullBasis (σ:=σ) n).repr (0 : HermitianMatrix (Word σ n))=0 from map_zero _]
    apply PiLp.ext
    intro j
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (fullBasis n j) (marginalDifference n X)=0
    have he := hf j
    rw [fullCoefficient,fullAdjoint,LinearMap.adjoint_inner_left] at he
    exact he
  · intro hz j
    rw [fullCoefficient,fullAdjoint,LinearMap.adjoint_inner_left,hz,inner_zero_right]

def prefixH (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef) (n : ℕ) (hn : 3≤n) :=
  HermitianMatrix.ofMatrix _ (physicalWindow h (n+1) (by omega) 0)
    (physicalWindow_psd h hh (n+1) (by omega) 0).isHermitian

theorem cutoffJ_hermitian (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 3≤n) :
    (cutoffJ h (n+1) (by omega)).IsHermitian := by
  have he := (cutoff_plus_open_psd h hh hup (n+1) (by omega)).isHermitian.sub
    (openAt_psd h hh (n+1) (by omega)).isHermitian
  simpa only [add_sub_cancel_right] using he

def objectiveH (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 3≤n) :=
  HermitianMatrix.ofMatrix _ (cutoffJ h (n+1) (by omega)) (cutoffJ_hermitian h hh hup n hn)

theorem raw_slack_coordinates (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 3≤n)
    (delta : ℝ) (Y : HermitianMatrix (Word σ n)) :
    HermitianMatrix.toMatrix _ (objectiveH h hh hup n hn-delta • prefixH h hh n hn+fullAdjoint n Y)=
      conservativeSlack h (n+1) (by omega) delta (HermitianMatrix.toMatrix _ Y) := by
  simp only [objectiveH,prefixH,fullAdjoint_formula,coboundaryH,
    HermitianMatrix.toMatrix_add,HermitianMatrix.toMatrix_sub,HermitianMatrix.toMatrix_smul,
    HermitianMatrix.toMatrix_ofMatrix,conservativeSlack,coboundary]
  rfl

theorem certificate_values_eq (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef) (n : ℕ) (hn : 3≤n) :
    certificateValues (prefixH h hh n hn) (objectiveH h hh hup n hn) (fullCoefficient n)=
      conservativeValues h (n+1) (by omega) := by
  ext delta
  constructor
  · rintro ⟨a,ha⟩
    rw [coefficients_to_auxiliary,raw_slack_coordinates] at ha
    exact ⟨HermitianMatrix.toMatrix _ (∑ j,a j • fullBasis n j),
      HermitianMatrix.toMatrix_isHermitian _ _,ha⟩
  · rintro ⟨Y,hY,ha⟩
    let B := HermitianMatrix.ofMatrix _ Y hY
    refine ⟨fun j => (fullBasis n).repr B j,?_⟩
    rw [← auxiliary_to_coefficients,raw_slack_coordinates]
    simpa only [B,HermitianMatrix.toMatrix_ofMatrix] using ha

theorem prefix_trace_positive (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hne : h≠0) (n : ℕ) (hn : 3≤n) :
    0 < inner ℝ (prefixH h hh n hn) (identityPoint (κ:=Word σ (n+1))) := by
  have hb : physicalWindow h (n+1) (by omega) 0≠0 := by
    intro hz
    have hz' : rightPad h (n+1-2)=0 := by
      apply castHom_injective (show 2+(n+1-2)=n+1 by omega)
      simpa only [castHom_apply,physicalWindow,window_zero,map_zero] using hz
    apply hne
    apply rightPad_injective 2 (n+1-2)
    simpa only [B22Continuation.MPSPhysicalBufferAnnihilation.rightPad_zero] using hz'
  have hp := psd_trace_re_pos _ (physicalWindow_psd h hh (n+1) (by omega) 0) hb
  simpa only [HermitianMatrix.inner_eq_re_trace_mul,prefixH,identityPoint,
    HermitianMatrix.toMatrix_ofMatrix,Matrix.mul_one] using hp

#print axioms fullAdjoint_formula
#print axioms coefficient_trace_zero
#print axioms coefficients_to_auxiliary
#print axioms auxiliary_to_coefficients
#print axioms full_constraint_iff
#print axioms cutoffJ_hermitian
#print axioms raw_slack_coordinates
#print axioms certificate_values_eq
#print axioms prefix_trace_positive
end B22Continuation.MPSRawSDPLinearCoordinates
