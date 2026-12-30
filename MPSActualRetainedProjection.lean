import MPSActualPenaltyDomination
import MPSRetainedPenaltyScalar

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
set_option maxHeartbeats 190000
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace B22Continuation.MPSActualRetainedProjection
open B22Continuation.MPSWordNesting B22Continuation.MPSGroundProjection
open B22Continuation.MPSLocalParent B22Continuation.MPSPaddingTransport
open B22Continuation.MPSRightBufferBound B22Continuation.MPSFixedBufferBound
open B22Continuation.MPSBufferGroundSupport B22Continuation.MPSActualBufferGeometry
open B22Continuation.MPSPhysicalCutDecomposition B22Continuation.MPSZeroWitnessLocalFF
open B22Continuation.MPSCanonicalState B22Continuation.MPSCenteredBlockPlacement
open B22Continuation.MPSRawBufferPenalty
open B22Continuation.MPSOpenAtLength B22Continuation.MPSCutMomentBounds
open B22Continuation.MPSProjectionHilbertSchmidt B22Continuation.MPSPositiveProjectionBounds
open B22Continuation.MPSGeneralBufferEffectiveMoments B22Continuation.PSDTraceSupport
open B22Continuation.MPSRetainedPenaltyScalar B22Continuation.MPSPurificationNorms
variable {σ b κ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
  [Fintype b] [DecidableEq b] [Fintype κ] [DecidableEq κ]

open B22Continuation.MPSActualPenaltyDomination
/-- Actual physical one- and COMPLETE two-moment projection errors, for
arbitrary rectangular U. No zero-energy, trace-one or norm-one premise. -/
theorem actual_projection_moment_errors (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (U : Matrix (Word σ (s+(a+p)+1)) κ ℂ) :
    let H := openAt h (s+(a+p)+1) (by omega)
    let F := bufferFilter A s a p
    let W := rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep
    energy H U-2*Real.sqrt (energy (H*H) U*energy W U)≤energy H (F*U) ∧
      energy (H*H) (F*U)≤energy (H*H) U+12*Real.sqrt (energy (H*H) U*energy W U)+36*energy W U := by
  have hF := actual_bufferFilter_projection A s a p (by omega)
  have hW := rawBufferPenalty_psd A (s+a) h hh (s+(a+p)+1) hell hsep
  have hd := actual_penalty_domination A h hh s a p hell hsep
  have hcuts := physical_cuts_bounds h hh hup (s+a) (s+(a+p)+1) hell hsep
  have hB := sum_of_two_contractions _ _ hcuts.1 hcuts.2.1 hcuts.2.2.1 hcuts.2.2.2
  exact ⟨first_projection_bound _ _ _ (openAt_psd h hh _ (by omega)) hF.1 hF.2 hW hd.1 U,
    second_projection_bound _ _ _ _ (openAt_psd h hh _ (by omega)).isHermitian hF.1 hF.2 hB.1 hB.2
      hW hd.1 hd.2 (actual_cut_commutator A rho hrho h hh hff s a p hell hsep) U⟩

/-- The original retained-penalty conclusion with the actual physical
Hamiltonian, penalty and buffer filter. Constants have no core/volume factor. -/
theorem actual_retained_projection (A : σ → Matrix b b ℂ) (rho : Matrix b b ℂ)
    (hrho : rho.PosDef) (h : Matrix (Word σ 2) (Word σ 2) ℂ) (hh : h.PosSemidef)
    (hup : ((1 : Matrix (Word σ 2) (Word σ 2) ℂ)-h).PosSemidef)
    (hff : (h*localDensity A 2 rho).trace=0) (s a p : ℕ)
    (hell : 2≤s+a) (hsep : 2*(s+a)+2≤s+(a+p)+1)
    (U : Matrix (Word σ (s+(a+p)+1)) κ ℂ) (pen Rcal Bcap : ℝ)
    (hpen : 0≤pen) (hcap : 0<Bcap) (hRcap : Rcal≤Bcap)
    (hpen16 : 16*Bcap^2≤pen) (hpen72 : 72≤pen)
    (hpos : 0<energy (openAt h (s+(a+p)+1) (by omega)) U)
    (hbudget : energy (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega)) U+
      pen*energy (rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep) U≤
      Rcal*energy (openAt h (s+(a+p)+1) (by omega)) U) :
    let H := openAt h (s+(a+p)+1) (by omega)
    let F := bufferFilter A s a p
    energy H U/2≤energy H (F*U) ∧ 0<energy H (F*U) ∧
      energy (H*H) (F*U)/energy H (F*U)≤Rcal+4*Bcap*(6+Bcap)^2/pen := by
  have herr := actual_projection_moment_errors A rho hrho h hh hup hff s a p hell hsep U
  have hW := trace_pairing_re_nonneg (Matrix.posSemidef_self_mul_conjTranspose U)
    (rawBufferPenalty_psd A (s+a) h hh (s+(a+p)+1) hell hsep)
  have hH := (openAt_psd h hh (s+(a+p)+1) (by omega)).isHermitian
  have hN := norm_action_sq (openAt h (s+(a+p)+1) (by omega)) U
  rw [hH.eq] at hN
  have hM : 0≤energy (openAt h (s+(a+p)+1) (by omega)*openAt h (s+(a+p)+1) (by omega)) U := by
    rw [← hN];positivity
  change 0≤energy (rawBufferPenalty A (s+a) h (s+(a+p)+1) hell hsep) U at hW
  have hR : 0≤Rcal := by
    have hpw := mul_nonneg hpen hW
    nlinarith only [hM,hpw,hbudget,hpos]
  exact retained_penalty_ratio _ _ _ _ _ Rcal Bcap pen hpos hM hW hR hcap hRcap
    hpen16 hpen72 hbudget herr.1 herr.2

#print axioms actual_projection_moment_errors
#print axioms actual_retained_projection
end B22Continuation.MPSActualRetainedProjection
